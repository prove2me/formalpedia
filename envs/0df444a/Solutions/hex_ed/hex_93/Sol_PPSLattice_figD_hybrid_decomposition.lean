-- Prove2me | solution 1 for PPSLattice.figD_hybrid_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:34:10.263236+00:00
-- url     : https://prove2.me/submissions/c25569d0-c2c8-4a68-8453-ccd576d893cf

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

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

#print axioms BeyondDS.untup_tup_checked
#print axioms PPSLattice.decMat_encMat_checked

namespace PPSLattice

/-- Substitute the homomorphic evaluation identity into the Figure 1 arithmetic.
The target bit controls whether the original plaintext projection cancels. -/
theorem construction46_row_noise {q n p m lam : ℕ}
    (A : Matrix (Fin n) (Fin p) (ZMod q)) (AS : Matrix (Fin n) (Fin m) (ZMod q))
    (H : Matrix (Fin p) (Fin m) (ZMod q)) (G : Matrix (Fin n) (Fin m) (ZMod q))
    (R : Matrix (Fin m) (Fin lam) (ZMod q)) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (S : Matrix (Fin 1) (Fin n) (ZMod q)) (e : Matrix (Fin 1) (Fin p) (ZMod q))
    (et tg : Matrix (Fin 1) (Fin lam) (ZMod q)) (bit : Bool)
    (hAS : AS = A * H + (if bit then G else 0)) (hRight : G * R = P) :
    S * (AS * R) - S * P + et + tg =
      (S * A + e) * (H * R) + et + tg - e * (H * R) -
        (if bit then 0 else S * P) := by
  have hCore : S * (AS * R) = S * (A * (H * R)) + (if bit then S * P else 0) := by
    rw [hAS]
    cases bit <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hRight]
  rw [hCore, Matrix.add_mul, Matrix.mul_assoc]
  cases bit <;> simp <;> abel

/-- The exact dynamic coordinate of Figure 1 consists of the expression obtained
from the public noisy vector, minus the propagated noise. The projection of P
also remains when the target bit is zero. -/
theorem _root_.solution {q n p m lam : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin p) (ZMod q)) (AS : Matrix (Fin n) (Fin m) (ZMod q))
    (H : Matrix (Fin p) (Fin m) (ZMod q)) (G : Matrix (Fin n) (Fin m) (ZMod q))
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (s : Fin n → ZMod q) (e : Fin p → ZMod q)
    (et tg : Fin lam → ZMod q) (bit : Bool)
    (hAS : AS = A * H + (if bit then G else 0)) (hRight : G * gadgetInv q n m P = P)
    (j : Fin lam) :
    figD q n m lam s P et tg (encMat q AS) j =
      (∑ k : Fin p, ((∑ t : Fin n, s t * A t k) + e k) *
        (H * gadgetInv q n m P) k j) + et j + tg j -
      (∑ k : Fin p, e k * (H * gadgetInv q n m P) k j) -
      (if bit then 0 else ∑ t : Fin n, s t * P t j) := by
  let Sr : Matrix (Fin 1) (Fin n) (ZMod q) := Matrix.of fun _ k => s k
  let er : Matrix (Fin 1) (Fin p) (ZMod q) := Matrix.of fun _ k => e k
  let tr : Matrix (Fin 1) (Fin lam) (ZMod q) := Matrix.of fun _ k => et k
  let gr : Matrix (Fin 1) (Fin lam) (ZMod q) := Matrix.of fun _ k => tg k
  have h := congrArg (fun M : Matrix (Fin 1) (Fin lam) (ZMod q) => M 0 j)
    (construction46_row_noise A AS H G (gadgetInv q n m P) P Sr er tr gr bit hAS hRight)
  cases bit <;>
    simpa [figD, decMat_encMat_checked, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Sr, er, tr, gr] using h

end PPSLattice

#print axioms solution
