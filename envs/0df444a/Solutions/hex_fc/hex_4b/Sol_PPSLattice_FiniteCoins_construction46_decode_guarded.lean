-- Prove2me | solution 1 for PPSLattice.FiniteCoins.construction46_decode_guarded
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:01:05.972645+00:00
-- url     : https://prove2.me/submissions/7b68b88f-788f-4a93-87c3-4d24214867c6

import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_69.hex_ce.Def_PPSLattice_normInf
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Theorems.hex_ed.hex_93.Thm_PPSLattice_figD_hybrid_decomposition
import Theorems.hex_53.hex_56.Thm_PPSLattice_tgLaw_rounding_stable
open QAlgorithms.Complexity
open scoped BigOperators ENNReal
set_option autoImplicit false

set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

private theorem sum_binary_digits (v k : ℕ) (hv : v < 2 ^ k) :
    (∑ t ∈ Finset.range k, if v.testBit t then 2 ^ t else 0) = v := by
  have hfilter : (Finset.range k).filter (fun t => v.testBit t) = v.bitIndices.toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
    refine ⟨And.right, fun ht => ⟨?_, ht⟩⟩
    by_contra h
    have hvt : v < 2 ^ t := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt hvt] at ht
  rw [← Finset.sum_filter, hfilter, List.sum_toFinset _ v.bitIndices_nodup]
  exact v.sum_map_two_pow_bitIndices

/-- The published binary digit decomposition is a right inverse to left multiplication
by the gadget matrix, including when its binary blocks are padded with extra columns. -/
theorem gadget_mul_gadgetInv {q n m c : ℕ} [NeZero q]
    (hq : 1 < q) (hm : n * Nat.clog 2 q ≤ m)
    (P : Matrix (Fin n) (Fin c) (ZMod q)) :
    gadget q n m * gadgetInv q n m P = P := by
  classical
  let k := Nat.clog 2 q
  have hk : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    have hqk : q ≤ 2 ^ k := Nat.le_pow_clog (by decide) q
    simp [he] at hqk
    omega
  ext i j
  rw [Matrix.mul_apply]
  let sameRow (r : Fin m) : Prop := r.val < k * n ∧ r.val / k = i.val
  let digitColumn (t : Fin k) : Fin m := ⟨k * i.val + t.val, by
    have hstep := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at hstep
    have hb : k * n ≤ m := by simpa [k, Nat.mul_comm] using hm
    omega⟩
  have hcolumnBound (t : Fin k) : (digitColumn t).val < k * n := by
    change k * i.val + t.val < k * n
    have hstep := Nat.mul_le_mul_left k i.isLt
    rw [Nat.mul_succ] at hstep
    omega
  have hcolumnDiv (t : Fin k) : (digitColumn t).val / k = i.val := by
    simp [digitColumn, Nat.mul_add_div hk, Nat.div_eq_of_lt t.isLt]
  have hcolumnMod (t : Fin k) : (digitColumn t).val % k = t.val := by
    simp [digitColumn, Nat.mod_eq_of_lt t.isLt]
  calc
    (∑ r : Fin m, gadget q n m i r * gadgetInv q n m P r j) =
        ∑ r ∈ Finset.univ.filter sameRow, gadget q n m i r * gadgetInv q n m P r j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hr
      have hnr : ¬ sameRow r := by simpa using hr
      have hg : gadget q n m i r = 0 := by
        change (if sameRow r then (2 : ZMod q) ^ (r.val % k) else 0) = 0
        exact if_neg hnr
      rw [hg, zero_mul]
    _ = ∑ t : Fin k, if (P i j).val.testBit t.val then (2 : ZMod q) ^ t.val else 0 := by
      apply Finset.sum_bij'
        (fun r _ => (⟨r.val % k, Nat.mod_lt _ hk⟩ : Fin k)) (fun t _ => digitColumn t)
      · simp
      · intro t _
        simp [sameRow, hcolumnBound t, hcolumnDiv t]
      · intro r hr
        have hh : r.val / k = i.val := (Finset.mem_filter.mp hr).2.2
        apply Fin.ext
        change k * i.val + r.val % k = r.val
        rw [← hh]
        exact Nat.div_add_mod _ _
      · intro t _
        apply Fin.ext
        exact hcolumnMod t
      · intro r hr
        have hh := (Finset.mem_filter.mp hr).2
        have hi : (⟨r.val / k, Nat.div_lt_of_lt_mul hh.1⟩ : Fin n) = i := Fin.ext hh.2
        change
          (if r.val < k * n ∧ r.val / k = i.val then (2 : ZMod q) ^ (r.val % k) else 0) *
            (if h : r.val < k * n then
              if (P ⟨r.val / k, Nat.div_lt_of_lt_mul h⟩ j).val.testBit (r.val % k)
              then 1 else 0
              else 0) = _
        rw [if_pos hh, dif_pos hh.1, hi]
        split <;> simp [*]
    _ = P i j := by
      rw [Fin.sum_univ_eq_sum_range
        (fun t : ℕ => if (P i j).val.testBit t then (2 : ZMod q) ^ t else 0)]
      have hv : (P i j).val < 2 ^ k :=
        (ZMod.val_lt (P i j)).trans_le (Nat.le_pow_clog (by decide) q)
      have hsum := congrArg (fun a : ℕ => (a : ZMod q)) (sum_binary_digits _ _ hv)
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
        ZMod.natCast_zmod_val] using hsum

end PPSLattice

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem ofFn_flatten_length {α : Type} {n : ℕ} (v : Fin n → List α) (w : ℕ)
    (hW : ∀ i, (v i).length = w) : (List.ofFn v).flatten.length = n*w := by
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def, hW]

private theorem take_drop_ofFn_blocks_append {α : Type} {n : ℕ} (v : Fin n → List α) (w : ℕ)
    (hW : ∀ i, (v i).length = w) (tail : List α) (i : Fin n) :
    ((((List.ofFn v).flatten ++ tail).drop (i.val*w)).take w) = v i := by
  have hLen := ofFn_flatten_length v w hW
  have hi := Nat.mul_le_mul_right w i.isLt.le
  rw [List.drop_append_of_le_length (hi.trans_eq hLen.symm), List.take_append_of_le_length (by
    rw [List.length_drop]
    have hn := Nat.mul_le_mul_right w i.isLt
    rw [Nat.succ_mul] at hn
    omega)]
  exact take_drop_ofFn_blocks w v hW i

private theorem encElems_ofFn {q n : ℕ} (lam base : ℕ) (r : List ℕ)
    (v : Fin n → ZMod q) :
    encElems q lam base r (List.ofFn v) =
      (List.ofFn fun i : Fin n => AvoidPlast.fixedBits (Nat.clog 2 q+lam)
        ((v i).val+q*r.getD (base+i.val) 0)).flatten := by
  unfold encElems
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem encElems_length {q n : ℕ} (lam base : ℕ) (r : List ℕ) (v : Fin n → ZMod q) :
    (encElems q lam base r (List.ofFn v)).length = n*(Nat.clog 2 q+lam) := by
  rw [encElems_ofFn]
  exact ofFn_flatten_length _ _ (by intro i; simp [AvoidPlast.fixedBits])

private theorem encElems_append_at (q lam base : ℕ) (r : List ℕ) (a b : List (ZMod q)) :
    encElems q lam base r (a++b) =
      encElems q lam base r a ++ encElems q lam (base+a.length) r b := by
  unfold encElems
  rw [List.mapIdx_append, List.flatten_append]
  simp [Nat.add_comm,Nat.add_left_comm]

/-- Each encoded Figure 1 element reads back to its original field value, including when the
input contains later packed blocks and the payload mask. -/
theorem decVec_encElems_append {q n : ℕ} [NeZero q] (lam base : ℕ) (r : List ℕ)
    (v : Fin n → ZMod q) (tail : Str)
    (hr : ∀ k, r.getD k 0 < 2^(Nat.clog 2 q+lam)/q) :
    decVec q (Nat.clog 2 q+lam) n (encElems q lam base r (List.ofFn v) ++ tail) = v := by
  funext i
  unfold decVec
  rw [encElems_ofFn, take_drop_ofFn_blocks_append]
  · rw [decBin_fixedBits_of_lt]
    · simp [Nat.cast_add, Nat.cast_mul]
    · calc
        _ < q*(r.getD (base+i.val) 0+1) := by
          rw [Nat.mul_add,Nat.mul_one]
          have h := ZMod.val_lt (v i)
          omega
        _ ≤ q*(2^(Nat.clog 2 q+lam)/q) := Nat.mul_le_mul_left _ (hr _)
        _ ≤ _ := Nat.mul_div_le ..
  · intro j
    simp [AvoidPlast.fixedBits]

private theorem xorStr_unmask_ofFn (n : ℕ) (mask : Fin n → Bool) (mu : Str) (hmu : mu.length = n) :
    xorStr (List.ofFn fun i : Fin n => xor (mask i) (mu.getD i.val false)) (List.ofFn mask) = mu := by
  apply List.ext_getElem
  · simp [xorStr,hmu]
  · intro i hi hj
    simp only [xorStr, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
    cases mask ⟨i,by omega⟩ <;> cases mu[i] <;> rfl

/-- Decoding Figure 1's packed field elements and then removing the guarded tag recovers
the payload when the propagated noise satisfies the exact integer guard bound. -/
theorem guardedFigure_decryption {q n m N lam B : ℕ} [NeZero q]
    (hq : 4*B+3 < q) (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q))
    (AS : Matrix (Fin n) (Fin m) (ZMod q)) (H : Matrix (Fin (Nat.clog 2 N*m)) (Fin m) (ZMod q))
    (G : Matrix (Fin n) (Fin m) (ZMod q)) (s : Fin n → ZMod q)
    (e : Fin (Nat.clog 2 N*m) → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (i : ℕ) (mu : Str) (r : List ℕ)
    (hAS : AS = (A-kronG q n m (Nat.clog 2 N) (encvec N i))*H+G)
    (hG : G * gadgetInv q n m P = P) (hmu : mu.length = lam)
    (hr : ∀ k, r.getD k 0 < 2^(Nat.clog 2 q+lam)/q)
    (hTag : ∀ j, tg j ∈ (tgLaw q B).support)
    (noise : Fin lam → ℤ) (hNoise : ∀ j, |noise j| ≤ (B : ℤ))
    (hNoiseMod : ∀ j, (noise j : ZMod q) = et j - ∑ a, e a * (H * gadgetInv q n m P) a j) :
    let out := figOut q n m N lam A s e P et tg i mu r (encMat q AS)
    let len := Nat.clog 2 q + lam
    let c := decVec q len (Nat.clog 2 N*m) out
    let P' : Matrix (Fin n) (Fin lam) (ZMod q) := Matrix.of fun a j =>
      decVec q len (n*lam) (out.drop (Nat.clog 2 N*m*len)) (finProdFinEquiv (a,j))
    let d := decVec q len lam (out.drop ((Nat.clog 2 N*m+n*lam)*len))
    let h := (out.drop ((Nat.clog 2 N*m+n*lam+lam)*len)).take lam
    xorStr h (List.ofFn fun j => round2 (d j - ∑ a, c a * (H*gadgetInv q n m P') a j)) = mu := by
  let z := Nat.clog 2 N*m
  let len := Nat.clog 2 q+lam
  let cv : Fin z → ZMod q := fun j =>
    (∑ t, s t * (A - kronG q n m (Nat.clog 2 N) (encvec N i)) t j) + e j
  let pv : Fin (n*lam) → ZMod q := fun t => P (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let dv := figD q n m lam s P et tg (encMat q AS)
  let hv : Str := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)
  let cb := encElems q lam 0 r (List.ofFn cv)
  let pb := encElems q lam z r (List.ofFn pv)
  let db := encElems q lam (z+n*lam) r (List.ofFn dv)
  have hlc : cb.length = z*len := encElems_length .. 
  have hlp : pb.length = (n*lam)*len := encElems_length ..
  have hld : db.length = lam*len := encElems_length ..
  have hlh : hv.length = lam := List.length_ofFn
  have hOut : figOut q n m N lam A s e P et tg i mu r (encMat q AS) = cb ++ pb ++ db ++ hv := by
    rw [figOut_eq_pre_append_dynamic]
    unfold figPreOut figDynamicOut
    rw [encElems_append_at]
    simp [cb,pb,db,hv,cv,pv,dv,z,List.append_assoc]
  have hc : decVec q len z (cb++pb++db++hv) = cv := by
    rw [List.append_assoc,List.append_assoc]
    exact decVec_encElems_append lam 0 r cv _ hr
  have hpv : decVec q len (n*lam) ((cb++pb++db++hv).drop (z*len)) = pv := by
    rw [List.append_assoc,List.append_assoc,List.drop_left' hlc]
    exact decVec_encElems_append lam z r pv _ hr
  have hd : decVec q len lam ((cb++pb++db++hv).drop ((z+n*lam)*len)) = dv := by
    have hn : (cb++pb).length = (z+n*lam)*len := by simp [hlc,hlp,Nat.add_mul]
    rw [List.append_assoc,List.drop_left' hn]
    exact decVec_encElems_append lam (z+n*lam) r dv _ hr
  have hh : ((cb++pb++db++hv).drop ((z+n*lam+lam)*len)).take lam = hv := by
    have hn : (cb++pb++db).length = (z+n*lam+lam)*len := by simp [hlc,hlp,hld,Nat.add_mul,Nat.add_assoc]
    rw [List.drop_left' hn,List.take_of_length_le (by omega)]
  dsimp only
  rw [hOut]
  change xorStr (((cb++pb++db++hv).drop ((z+n*lam+lam)*len)).take lam)
    (List.ofFn fun j => round2 ((decVec q len lam ((cb++pb++db++hv).drop ((z+n*lam)*len))) j -
      ∑ a, (decVec q len z (cb++pb++db++hv)) a *
        (H * gadgetInv q n m (Matrix.of fun k j' =>
          (decVec q len (n*lam) ((cb++pb++db++hv).drop (z*len))) (finProdFinEquiv (k,j')))) a j)) = mu
  rw [hc,hpv,hd,hh]
  have hp : (Matrix.of fun k j => pv (finProdFinEquiv (k,j))) = P := by
    ext k j
    change P (finProdFinEquiv.symm (finProdFinEquiv (k,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (k,j))).2 = P k j
    simp
  rw [hp]
  have hRound : ∀ j, round2 (dv j - ∑ a, cv a * (H*gadgetInv q n m P) a j) = round2 (tg j) := by
    intro j
    have hs := figD_hybrid_decomposition (A-kronG q n m (Nat.clog 2 N) (encvec N i)) AS H G P s e et tg
      true (by simpa using hAS) hG j
    have hv' : dv j - ∑ a, cv a * (H*gadgetInv q n m P) a j = tg j + (noise j : ZMod q) := by
      dsimp only [dv,cv]
      rw [hs,hNoiseMod]
      simp only [↓reduceIte, sub_zero]
      abel
    rw [hv']
    exact tgLaw_rounding_stable (by omega) _ (hTag j) _ (hNoise j)
  simp_rw [hRound]
  exact xorStr_unmask_ofFn lam _ mu hmu

end PPSLattice.FiniteCoins

open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def centered {q : ℕ} (x : ZMod q) : ℤ :=
  if x.val ≤ q-x.val then x.val else (x.val : ℤ)-q

private theorem centered_mod {q : ℕ} [NeZero q] (x : ZMod q) : (centered x : ZMod q) = x := by
  unfold centered
  split
  · exact (Int.cast_natCast x.val).trans (ZMod.natCast_zmod_val x)
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,sub_zero]
    exact ZMod.natCast_zmod_val x

private theorem centered_abs {q : ℕ} [NeZero q] (x : ZMod q) : |centered x| = (cnorm x : ℤ) := by
  have hv := ZMod.val_lt x
  unfold centered cnorm
  split
  · rename_i h
    rw [Nat.min_eq_left h]
    exact abs_of_nonneg (by exact_mod_cast Nat.zero_le x.val)
  · rw [Nat.min_eq_right (by omega), abs_of_nonpos (by omega), Nat.cast_sub hv.le]
    ring

private def gadgetBit (q n m : ℕ) {lam : ℕ} (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (b : Fin m) (j : Fin lam) : ℤ :=
  if h : b.val < Nat.clog 2 q*n then
    if (P ⟨b.val / Nat.clog 2 q,Nat.div_lt_of_lt_mul h⟩ j).val.testBit (b.val % Nat.clog 2 q)
      then 1 else 0
  else 0

private theorem gadgetBit_mod {q n m lam : ℕ} (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (b : Fin m) (j : Fin lam) : (gadgetBit q n m P b j : ZMod q) = gadgetInv q n m P b j := by
  unfold gadgetBit gadgetInv
  rw [Matrix.of_apply]
  split <;> simp

private theorem gadgetBit_abs_le {q n m lam : ℕ} (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (b : Fin m) (j : Fin lam) : |gadgetBit q n m P b j| ≤ 1 := by
  unfold gadgetBit
  split <;> first | split <;> simp | simp

/-- A deterministic bound for the integer perturbation after Figure 1 decryption.
Uses the exact source entrywise matrix norm and the 0/1 gadget decomposition. -/
theorem construction46_noise_bound {q n a m lam T U : ℕ} [NeZero q]
    (H : Matrix (Fin a) (Fin m) (ZMod q)) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (e : Fin a → ℤ) (et : Fin lam → ℤ)
    (he : ∀ k, |e k| ≤ (T : ℤ)) (het : ∀ j, |et j| ≤ (U : ℤ)) :
    ∃ noise : Fin lam → ℤ,
      (∀ j, (noise j : ZMod q) = (et j : ZMod q) -
        ∑ k, (e k : ZMod q) * (H * gadgetInv q n m P) k j) ∧
      (∀ j, |noise j| ≤ ((U + a*m*T*normInf H : ℕ) : ℤ)) := by
  let v (k : Fin a) (b : Fin m) (j : Fin lam) :=
    e k * centered (H k b) * gadgetBit q n m P b j
  refine ⟨fun j => et j - ∑ k, ∑ b, v k b j, ?_, ?_⟩
  · intro j
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [v, Int.cast_mul, centered_mod, gadgetBit_mod, Matrix.mul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_assoc]
  · intro j
    have hSup (k : Fin a) (b : Fin m) : cnorm (H k b) ≤ normInf H := by
      exact Finset.le_sup (f := fun p : Fin a × Fin m => cnorm (H p.1 p.2))
        (Finset.mem_univ (k,b))
    have hv (k : Fin a) (b : Fin m) : |v k b j| ≤ (T * normInf H : ℕ) := by
      simp only [v, abs_mul, centered_abs, Nat.cast_mul]
      calc
        _ ≤ ((T : ℤ)*(normInf H : ℤ))*1 := by
          gcongr
          · exact he k
          · exact_mod_cast hSup k b
          · exact gadgetBit_abs_le P b j
        _ = _ := mul_one _
    have hSum (k : Fin a) : |∑ b, v k b j| ≤ (m : ℤ)*(T * normInf H : ℕ) := by
      calc
        _ ≤ ∑ b, |v k b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, ((T * normInf H : ℕ) : ℤ) := Finset.sum_le_sum fun b _ => hv k b
        _ = _ := by simp
    calc
      _ ≤ |et j|+|∑ k, ∑ b, v k b j| := abs_sub _ _
      _ ≤ (U : ℤ) + (∑ k, |∑ b, v k b j|) := add_le_add (het j) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (U : ℤ) + ∑ _ : Fin a, (m : ℤ)*(T*normInf H : ℕ) :=
        add_le_add_right (Finset.sum_le_sum fun k _ => hSum k) _
      _ = _ := by simp [Nat.cast_add,Nat.cast_mul]; ring

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity
open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem xorStr_twice (mask msg : Str) (h : msg.length ≤ mask.length) :
    xorStr (xorStr mask msg) mask = msg := by
  apply List.ext_getElem
  · simp [xorStr,Nat.min_eq_right h,Nat.min_eq_left h]
  · intro i hi hj
    simp only [xorStr,List.getElem_zipWith]
    cases mask[i] <;> cases msg[i] <;> rfl

/-- The actual Construction 4.6 decoder returns the original payload for every guarded
realization whose integer noises satisfy the stated deterministic bound. -/
theorem _root_.solution
    (P : Params) (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (lam N i : ℕ) (S : Finset ℕ)
    (mu key encAS nonce garbled : Str) (T U : ℕ)
    (hi : i ∈ S) (hmu : mu.length = lam) (hq : 4*P.B lam N+3 < P.q lam N)
    (hMask : garbled.length ≤ (F.eval key nonce).length)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N * P.m lam N)) (ZMod (P.q lam N)))
    (AS : Matrix (Fin (P.n lam N)) (Fin (P.m lam N)) (ZMod (P.q lam N)))
    (s : Fin (P.n lam N) → ZMod (P.q lam N)) (e : Fin (Nat.clog 2 N * P.m lam N) → ℤ)
    (Pm : Matrix (Fin (P.n lam N)) (Fin lam) (ZMod (P.q lam N)))
    (et : Fin lam → ℤ) (tg : Fin lam → ZMod (P.q lam N)) (r : List ℕ)
    (he : ∀ k, |e k| ≤ (T : ℤ)) (het : ∀ j, |et j| ≤ (U : ℤ))
    (hTags : ∀ j, tg j ∈ (tgLaw (P.q lam N) (P.B lam N)).support)
    (hCoins : ∀ k, r.getD k 0 < 2^(Nat.clog 2 (P.q lam N)+lam)/(P.q lam N))
    (hEval : G.eval garbled encAS =
      figOut (P.q lam N) (P.n lam N) (P.m lam N) N lam A s (fun k => (e k : ZMod (P.q lam N))) Pm
        (fun j => (et j : ZMod (P.q lam N))) tg i mu r (encMat (P.q lam N) AS))
    (hAS : AS = (A-kronG (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) (encvec N i)) *
      H.evalFX (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) A (memCircuit N S) (encvec N i) +
      gadget (P.q lam N) (P.n lam N) (P.m lam N))
    (hBudget : U + (Nat.clog 2 N * P.m lam N) * P.m lam N * T *
      normInf (H.evalFX (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) A
        (memCircuit N S) (encvec N i)) ≤ P.B lam N) :
    (construction46 P K sC H F G).decode lam N (encMat (P.q lam N) A) S (BeyondDS.tup [key,encAS]) i
      (BeyondDS.tup [nonce,xorStr (F.eval key nonce) garbled]) = some mu := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let Hs := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N i)
  letI : NeZero q := ⟨by dsimp [q]; omega⟩
  obtain ⟨noise,hNoiseMod,hNoise⟩ := construction46_noise_bound Hs Pm e et he het
  have hb (j : Fin lam) : |noise j| ≤ (P.B lam N : ℤ) :=
    (hNoise j).trans (by exact_mod_cast hBudget)
  have hG := gadget_mul_gadgetInv (q := q) (n := n) (m := m)
    (by dsimp [q]; omega) (by rfl) Pm
  have h := guardedFigure_decryption hq A AS Hs (gadget q n m) s
    (fun k => (e k : ZMod q)) Pm (fun j => (et j : ZMod q)) tg i mu r hAS hG hmu hCoins hTags
    noise hb hNoiseMod
  simp only [construction46, if_pos hi, BeyondDS.untup_tup_checked, List.getD_cons_zero,
    List.getD_cons_succ, xorStr_twice _ _ hMask, hEval, decMat_encMat_checked]
  exact congrArg some h

end PPSLattice.FiniteCoins

#print axioms solution
