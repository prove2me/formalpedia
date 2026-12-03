-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.counted_group_open_bounds
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:56:57.327988+00:00
-- url     : https://prove2.me/submissions/4c08f6ce-8344-4573-8cc2-67952cfc2be2

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Theorems.hex_4b.hex_ad.Thm_ExactPatternStream_ImplementationProof_counted_child_bounds

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

end ExactPatternStream.ResidualProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end ExactPatternStream.MainProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_widths {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    1 ≤ hashB σ m ∧ levelBits σ m 0 ≤ bigL σ m ∧
      (∀ i, 0 < i → levelBits σ m i ≤ 2 * hashB σ m) := by
  let A := Nat.clog 2 (m + σ)
  let L := bigL σ m
  let q := Nat.clog 2 L
  have ha : 0 < A := Nat.clog_pos (by decide) (by omega)
  have hL : 8 ≤ L := by dsimp [L,bigL]; omega
  have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
  have hp : L ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hcnt : kCnt σ m ≤ q + 2 := by
    apply Nat.clog_le_of_le_pow
    change 4*L ≤ 2^(q+2)
    rw [pow_add]; omega
  have he : expBits σ m ≤ q+1 := by
    apply Nat.clog_le_of_le_pow
    change L+1 ≤ 2^(q+1)
    rw [pow_succ]; omega
  have hzero : Nat.clog 2 (σ+2) ≤ A+1 := by
    apply Nat.clog_le_of_le_pow
    have hpowA : m+σ ≤ 2^A := Nat.le_pow_clog (by decide : 1 < 2) (m+σ)
    change σ+2 ≤ 2^(A+1)
    rw [pow_succ]; omega
  change 1 ≤ 16*q ∧ levelBits σ m 0 ≤ L ∧ _
  refine ⟨by omega,?_,?_⟩
  · simp only [levelBits,if_true]; change _ ≤ 8*A; omega
  · intro i hi
    simp only [levelBits,if_neg (by omega : i≠0),bCnt]
    change 2+16*q+(kCnt σ m+1+expBits σ m) ≤ 2*(16*q)
    omega

private theorem lemma92PackedBudget_log_level {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
  let g := (lvl B i).c+2
  let d := Nat.clog 2 g
  let b := hashB σ m
  let w := levelBits σ m i
  let L := bigL σ m
  have hg : 2 ≤ g := by dsimp [g]; omega
  have hd : 0 < d := Nat.clog_pos (by decide) (by omega)
  have hpow : g ≤ 2^d := Nat.le_pow_clog (by decide) _
  obtain ⟨hb,hw0,hwi⟩ := packed_widths hσ hm
  have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
  let z := if i=0 then L else 0
  have hw : (w:ℝ) ≤ 2*(b:ℝ)*(2:ℝ)^z := by
    by_cases hi : i=0
    · subst i
      have hL : L ≤ 2^L := (Nat.lt_pow_self (by decide : 1 < 2)).le
      have hl : (levelBits σ m 0:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hw0.trans hL
      simpa [z,w] using hl.trans (le_mul_of_one_le_left (by positivity) (by linarith : 1≤2*(b:ℝ)))
    · simpa [w,z,hi] using (show (levelBits σ m i:ℝ)≤2*(b:ℝ) by exact_mod_cast hwi i (by omega))
  have hdiv : (g:ℝ)*w/b ≤ 2*g*(2:ℝ)^z := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)< b)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ)≤ g by positivity)]
  have hgr : (g:ℝ)≤(2:ℝ)^d := by exact_mod_cast hpow
  have hz : (1:ℝ)≤(2:ℝ)^z := one_le_pow₀ (by norm_num)
  have hgr2 : (2:ℝ)≤ g := by exact_mod_cast hg
  have harg : 2+(g:ℝ)*w/b ≤ (2:ℝ)^(2+d+z) := by
    rw [pow_add,pow_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hgr (by positivity : (0:ℝ)≤(2:ℝ)^z),
      le_mul_of_one_le_right (show 0≤(g:ℝ) by positivity) hz]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<2+(g:ℝ)*w/b) harg
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  change Real.logb 2 (2 + ((g*w:ℕ):ℝ)/b) ≤ 3*(d:ℝ)+_
  rw [Nat.cast_mul]
  have hz' : (z:ℝ) = if i=0 then (bigL σ m:ℝ) else 0 := by split_ifs with h <;> simp [z,L,h]
  rw [← hz']
  push_cast at hlog
  have : (1:ℝ)≤ d := by exact_mod_cast hd
  linarith

theorem packed_level_log {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) :=
  lemma92PackedBudget_log_level hσ hm B i

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

theorem residualPrime_bounds (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    2^(4*bigL σ m) < (residualPrime n m σ : ℕ) ∧
      Real.logb 2 (residualPrime n m σ : ℕ) ≤ ((64*(k+1)+33 : ℕ):ℝ)*Real.logb 2 n := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hn2 : (2:ℝ)≤ n := by exact_mod_cast (show 2≤ n by omega)
  have hr := firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)
  refine ⟨hr.2.1,?_⟩
  have hnpos : 1≤ n := by omega
  have hdom : n≤ n^(k+1) := Nat.le_self_pow (by omega) n
  have hdom' : n^k≤ n^(k+1) := Nat.pow_le_pow_right hnpos (by omega)
  let elln := Nat.log 2 n + 1
  have hnExp : n≤2^elln := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hlog : Nat.clog 2 (m+σ) ≤ 1+elln*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^elln)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnExp _)
      _ = 2^(1+elln*(k+1)) := by rw [pow_add 2 1 (elln*(k+1)),pow_one,pow_mul]
  have he : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ,Nat.mul_comm] using hr.2.2
  have hp : (0:ℝ)<(residualPrime n m σ:ℕ) := by exact_mod_cast (residualPrime n m σ).property.pos
  have hlogp := Real.logb_le_logb_of_le h2 hp (show ((residualPrime n m σ:ℕ):ℝ)≤(2:ℝ)^(4*bigL σ m+1) by exact_mod_cast he)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogp
  have h1 : 1≤ Real.logb 2 n := by
    simpa [Real.logb_self_eq_one h2] using (Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) hn2)
  have hE : (elln:ℝ) ≤ 2*Real.logb 2 n := by
    dsimp [elln]
    push_cast
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
    linarith
  have ht : (Nat.clog 2 (m+σ):ℝ) ≤ 1+(elln:ℝ)*((k:ℝ)+1) := by exact_mod_cast hlog
  dsimp [bigL] at hlogp
  push_cast at hlogp ⊢
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0≤(k:ℝ)+1 by positivity)]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem startBit_succ (width : ℕ → ℕ) (i : ℕ) :
    startBit width (i+1)=startBit width i+width i := Finset.sum_range_succ ..

theorem startBit_mono (width : ℕ → ℕ) : Monotone (startBit width) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [startBit_succ]; omega

end ExactPatternStream.PackedRAM
end

/- Stage.FieldArithmetic -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_square_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let p : ℕ := residualPrime n m σ
    p*p ≤ 2^((2*(64*(k+1)+33))*ell n) := by
  let C := 64*(k+1)+33
  let p : ℕ := residualPrime n m σ
  have h2 : (1:ℝ)<2 := by norm_num
  have hp : (0:ℝ)< p := by exact_mod_cast (residualPrime n m σ).property.pos
  have hnpos : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  have hlog := (residualPrime_bounds k n m σ hmn hn hσ).2
  have hell := MainProof.lt_pow_ell n
  have hlogn := Real.logb_le_logb_of_le h2 hnpos
    (show (n:ℝ)≤(2:ℝ)^(ell n) by exact_mod_cast hell.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogn
  have hcap : p≤2^(C*ell n) := by
    have hh : Real.logb 2 p ≤ Real.logb 2 ((2:ℝ)^(C*ell n)) := by
      rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one,Nat.cast_mul]
      exact hlog.trans (mul_le_mul_of_nonneg_left hlogn (by positivity))
    exact_mod_cast (Real.logb_le_logb h2 hp (by positivity)).mp hh
  calc
    p*p ≤ 2^(C*ell n)*2^(C*ell n) := Nat.mul_le_mul hcap hcap
    _ = _ := by rw [←pow_add]; congr 1; dsimp [C]; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem seeded_label_word_fits (k n m σ i : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n)
    (small : n ≤ 2*m) (nonempty : 1 ≤ σ) (alphabet : σ ≤ n^k) :
    levelBits σ m i ≤ (2*(64*(k+1)+33))*ell n := by
  let A := Nat.clog 2 (m+σ)
  let L := bigL σ m
  let w := (2*(64*(k+1)+33))*ell n
  let p : ℕ := residualPrime n m σ
  have A2 : 2 ≤ A := by
    by_contra! insufficient
    have b : m+σ ≤ 2^A := Nat.le_pow_clog (by decide) _
    have h : 2^A ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have qBound : Nat.clog 2 L ≤ 2*A := by
    apply Nat.clog_le_of_le_pow
    change 8*A ≤ 2^(2*A)
    rcases Nat.eq_or_lt_of_le A2 with h | h
    · rw [← h]
      decide
    · calc
        8*A ≤ 8*2^A := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2^(3+A) := by rw [pow_add]; rfl
        _ ≤ 2^(2*A) := Nat.pow_le_pow_right (by decide) (by omega)
  have pAbove : 2^(4*L) < p := (residualPrime_bounds k n m σ hmn hn alphabet).1
  have pSquare : p*p ≤ 2^w := residual_square_fits k n m σ hmn hn alphabet
  have squareBelow : 2^(8*L) < p*p := by
    rw [show 8*L=4*L+4*L by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt pAbove pAbove
  have wLarge : 8*L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (squareBelow.trans_le pSquare)
  have LA : L=8*A := rfl
  obtain ⟨_,root,rest⟩ := packed_widths nonempty (by omega : 1 ≤ m)
  cases i with
  | zero =>
    apply root.trans
    change L ≤ w
    omega
  | succ j =>
    apply (rest (j+1) (by omega)).trans
    change 2*(16*Nat.clog 2 L) ≤ w
    omega

end ExactPatternStream.MachineProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MainProof

theorem seed_moduli_fit (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n) (hσ : σ ≤ n^k) :
    let w := (64*(k+2)+2)*ell n
    hashPrime (hashB σ m) < 2^w ∧ (residualPrime n m σ : ℕ) < 2^w := by
  dsimp only
  let e := ell n
  have ep : 1≤ e := ell_pos n
  have nle : n≤2^e := (lt_pow_ell n).le
  have pos : 1≤ n := by omega
  have mle : m≤ n^(k+1) := hmn.trans (Nat.le_self_pow (by omega) n)
  have sle : σ≤ n^(k+1) := hσ.trans (Nat.pow_le_pow_right pos (by omega))
  have clog : Nat.clog 2 (m+σ) ≤ 1+e*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      m+σ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^e)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
      _ = _ := by rw [pow_add 2 1 (e*(k+1)),pow_one,pow_mul]
  have large : bigL σ m ≤ 8*(1+e*(k+1)) := Nat.mul_le_mul_left _ clog
  have logSelf : Nat.clog 2 (bigL σ m) ≤ bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have qle : hashQ (hashB σ m) ≤ 8*bigL σ m := by unfold hashQ hashB; omega
  let X := 2^(hashQ (hashB σ m)-1)
  obtain ⟨r,hr,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul X (by dsimp [X]; positivity)
  have hash : hashPrime (hashB σ m) ≤ 2^(hashQ (hashB σ m)+1) := calc
    _ ≤ r := Nat.find_min' _ ⟨hlo.le,hr⟩
    _ ≤ 2*X := hhi
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have res : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ'] using (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.2
  have cap : 8*bigL σ m+1 < (64*(k+2)+2)*e := by nlinarith
  dsimp [e] at cap
  exact ⟨hash.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    res.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_interval {base bits w a : ℕ} :
    a∈packedArea base bits w ↔ base≤ a ∧ a< base+(bits+w-1)/w := by
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have pos := Finset.mem_range.mp hj
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a-base,Finset.mem_range.mpr (by omega),?_⟩
    omega

theorem record_guard_write {base bits w offset : ℕ} (pos : 0< w) (within : offset≤ bits) :
    base+offset/w ∈ guardedRecordArea base bits w ∧
    base+offset/w+1 ∈ guardedRecordArea base bits w := by
  have cmp : offset/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  have words : (bits+2*w+w-1)/w = (bits+w-1)/w+2 := by
    rw [show bits+2*w+w-1=(bits+w-1)+2*w by omega,Nat.add_mul_div_right _ _ pos]
  have first : base ≤ base+offset/w := Nat.le_add_right _ _
  constructor
  · exact packed_area_interval.mpr ⟨first,by rw [words]; omega⟩
  · exact packed_area_interval.mpr ⟨first.trans (Nat.le_succ _),by rw [words]; omega⟩

end ExactPatternStream.PackedRAM
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

theorem projection_bank_budget (b q d : Nat) (hb : 4≤ b) (hq : 2*q≤ b) :
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤10*b*(d+1) := by
  have frame : 4*q+2≤3*b := by omega
  have pad : 4*q≤2*b := by omega
  calc
    _ ≤ d*(3*b)+2*b+(d+1)*(3*b) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left d frame) pad)
        (Nat.mul_le_mul_left (d+1) frame)
    _ ≤ _ := by
      rw [Nat.succ_mul d (3*b),Nat.mul_left_comm d 3 b,Nat.mul_add  (10*b) d 1,
        Nat.mul_one,Nat.mul_assoc 10 b d,Nat.mul_comm d b]
      omega

end ExactPatternStream.HashProof
end

/- Stage.ExpansionAlign -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

end ExactPatternStream.CompletenessProof
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

end ExactPatternStream.SoundProof
end

/- Stage.ProjectionRegionBudget -/
section
namespace ExactPatternStream.HashProof
open ImplementationProof

theorem projection_workspace_bits (D b : ℕ) (hb : 4 ≤ b) :
    projectionRegionBits D b + projectionJobBits D b ≤ 10*b*(D+1) := by
  have q : 2*hashQ b ≤ b := by unfold hashQ; omega
  exact projection_bank_budget b (hashQ b) D hb q

theorem projection_workspace_fits {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (B : List Level) (i : ℕ) (long : hashB σ m < hashInputWidth σ m B i) :
    let b := hashB σ m
    let D := hashRounds (hashInputWidth σ m B i) b
    projectionRegionBits D b + projectionJobBits D b ≤ countHashBits σ m i (lvl B i).c := by
  dsimp only
  let L := hashInputWidth σ m B i
  let b := hashB σ m
  let d := Nat.clog 2 ((lvl B i).c+2)
  have large : 1 < bigL σ m := by
    unfold bigL
    have h : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    omega
  have hb : 4 ≤ b := by
    have h : 0 < Nat.clog 2 (bigL σ m) := Nat.clog_pos (by decide) large
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  let tail := 3*d + (if i=0 then bigL σ m else 0)
  have castTail : (tail:ℝ) = 3*(d:ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
    dsimp [tail]
    split_ifs <;> push_cast <;> rfl
  have logle : Real.logb 2 (2+(L:ℝ)/b) ≤ (tail:ℝ) := by
    rw [castTail]
    exact packed_level_log hσ hm B i
  let total := projectionRegionBits (hashRounds L b) b + projectionJobBits (hashRounds L b) b
  have hcast : (total:ℝ) ≤ (10*b*(hashRounds L b+1):ℕ) := by
    exact_mod_cast projection_workspace_bits (hashRounds L b) b hb
  have rate := hcast.trans (projection_bits_le long hb)
  have final : (total:ℝ) ≤ (countHashBits σ m i (lvl B i).c:ℝ) := by
    change (total:ℝ) ≤ ((170*b*tail:ℕ):ℝ)
    push_cast
    exact rate.trans (mul_le_mul_of_nonneg_left logle (by positivity))
  exact_mod_cast final

end ExactPatternStream.HashProof
end

/- Stage.SeedRowWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open MainProof HashProof

theorem width_from_headers {k n m σ : ℕ} (hm : 1≤ m) (hmn : m≤ n) (hn : 3≤ n)
    (hσ : 1≤ σ) (bound : σ≤ n^k) :
    let w:=(8*(64*(k+2)+2))*ell n
    let q:=hashQ (hashB σ m)
    2*blockLen σ m<2^w ∧ 0< q ∧ 2*q< w ∧ hashPrime (hashB σ m)≤2^q ∧ (hashPrime (hashB σ m))^2<2^w := by
  let d:=(64*(k+2)+2)*ell n
  let w:=8*d
  have width_eq : (8*(64*(k+2)+2))*ell n=w := by simp [w,d,Nat.mul_assoc]
  dsimp only
  rw [width_eq]
  have cover : 2^(4*bigL σ m)<2^d :=
    (residualPrime_bounds k n m σ hmn hn bound).1.trans (seed_moduli_fit k n m σ hmn hn bound).2
  have ll : 4*bigL σ m< d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cover
  have logle : Nat.clog 2 (bigL σ m)≤ bigL σ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨_,r,hs⟩:=packed_widths hσ hm
  have raw : levelBits σ m 0< w := by dsimp [w]; omega
  have node : levelBits σ m 1< w := by
    have hn:=hs 1 (by decide)
    unfold hashB at hn
    dsimp [w]; omega
  have header : m+3 ≤ 2^(ell n+1) := by rw [pow_succ]; have:=lt_pow_ell n; omega
  have bp : Nat.clog 2 (bigL σ m)>0 := by
    have a : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    apply Nat.clog_pos (by decide)
    unfold bigL; omega
  have b4 : 4≤ hashB σ m := by unfold hashB; omega
  have qpos : 0< hashQ (hashB σ m) := by unfold hashQ; omega
  have lo : ell n≤ d := by
    have := Nat.le_mul_of_pos_left (ell n) (show 0<64*(k+2)+2 by omega)
    exact this
  have dpos : 2≤ d := by
    have :=Nat.mul_le_mul_left (64*(k+2)+2) (ell_pos n)
    dsimp [d]; omega
  have cnt : Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2 ≤ 2*w := by
    simp [levelBits] at raw node
    omega
  have width_bits : 2*w≤2^(d+4) := by
    have cover : d≤2^d := Nat.lt_two_pow_self.le
    dsimp [w]; rw [pow_add]; norm_num; omega
  have block : 2*blockLen σ m<2^w := calc
    _ ≤ 2 * (2^(ell n+1) * 2^(d+4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul header (cnt.trans width_bits))
    _ = 2^(1+(ell n+1)+(d+4)) := by simp only [pow_add,pow_one,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have hb : 2+hashB σ m+bCnt σ m< w := by simpa [levelBits] using node
  have both : 2*hashQ (hashB σ m)< w := by unfold hashQ; omega
  have pcap:=(prime_interval _ b4).2
  refine ⟨block,qpos,both,pcap,?_⟩
  calc
    _ ≤ (2^(hashQ (hashB σ m)))^2 := Nat.pow_le_pow_left pcap _
    _ = 2^(2*hashQ (hashB σ m)) := by rw [←pow_mul,Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) both

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.HashRoundCountBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open SoundProof ResidualProof

theorem row_count_condition {σ m g i : ℕ} (arity : g ≤ m+1) :
    g*levelBits σ m i + hashB σ m + 4 ≤ blockLen σ m := by
  let H := Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2
  have width : levelBits σ m i ≤ H := by unfold levelBits; dsimp [H]; split <;> omega
  have inside : g*levelBits σ m i ≤ (m+1)*H := Nat.mul_le_mul arity width
  have spare : hashB σ m+4 ≤ 2*H := by dsimp [H]; omega
  change _ ≤ (m+3)*H
  rw [show m+3=(m+1)+2 by omega,Nat.add_mul]
  omega

theorem promoted_count_room {σ k n w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ n) (hn : 3 ≤ n) (hs : 1 ≤ σ) (bound : σ ≤ n^k)
    (wide : (8*(64*(k+2)+2))*ell n ≤ w) {i : ℕ} (hi : i < topIndex (seededBuild P T s)) :
    let B := seededBuild P T s
    2*(hashInputWidth σ P.length B i+hashB σ P.length+4) < 2^w := by
  let L := lvl (seededBuild P T s) i
  have dim := dimensions (seededF s) (rawStr P) (rawStr T) i hi.le
  have hg := (adjacent (seededF s) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have groupSize : L.g ≤ P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have cap := (width_from_headers hm hmn hn hs bound).1
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  exact (Nat.mul_le_mul_left 2 (row_count_condition (σ:=σ) (i:=i) groupSize)).trans_lt (cap.trans_le pow)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.CounterSlotWidth -/
section
namespace ExactPatternStream.CounterProof

theorem counter_slot_width_fit (k n m σ : ℕ) (hmn : m ≤ n) (hσ : σ ≤ n^k) :
    let w := (2*(64*(k+1)+33))*ell n
    slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w := by
  let e := ell n
  let w := (2*(64*(k+1)+33))*e
  have ePos : 1 ≤ e := le_max_left _ _
  have nFit : n+1 ≤ 2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let b := (k+1)*e
  have nBound : n ≤ 2^b := by
    exact (Nat.le_of_succ_le nFit).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have sBound : σ ≤ 2^b := by
    calc
      σ ≤ n^k := hσ
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_of_succ_le nFit) _
      _ ≤ 2^b := by
        rw [←pow_mul,Nat.mul_comm e k]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have total : m+σ ≤ 2^(b+1) := by rw [pow_succ]; omega
  have big : bigL σ m ≤ 8*(b+1) := by
    unfold bigL
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow total)
  have prec : kCnt σ m ≤ 4*bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1<2)).le
  have exponent : Nat.clog 2 (Nat.log 2 n+1) ≤ e :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right (Nat.log_le_self 2 n) 1).trans nFit)
  have wf : w=128*b+66*e := by dsimp [w,b]; ring
  have extra : e+1 ≤ w := by omega
  change slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w
  constructor
  · unfold slotBits
    omega
  · have nBelow : n < 2^e := nFit
    calc
      2*n < 2*2^e := Nat.mul_lt_mul_of_pos_left nBelow (by decide)
      _ = 2^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) extra

end ExactPatternStream.CounterProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

theorem emitted_child_word_bounds {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length) (hn : 3≤ T.length)
    (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let g := L.c+2
    let n := T.length
    levelBits σ P.length L.i≤ w ∧ hashB σ P.length≤ w ∧ slotBits (kCnt σ P.length) n+1≤ w ∧
    n<2^w ∧ 4*P.length<2^w ∧ 2*Nat.clog 2 g<2^w := by
  intro L g n
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have f0 := (MachineProof.seeded_label_word_fits exponent n P.length σ L.i hmn hn short nonempty alphabet).trans word
  have f1 := (MachineProof.seeded_label_word_fits exponent n P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  have hash : hashB σ P.length≤ w := by simp [levelBits] at f1; omega
  have slot := (counter_slot_width_fit exponent n P.length σ hmn alphabet).1.trans word
  have size : L.P.length≤ P.length+1 := by
    simpa [L,seededBuild,rawStr] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have ar : g≤ n+1 := (adjacent (seededF seed) (rawStr P) (rawStr T) j live).span.trans
    (size.trans (Nat.succ_le_succ hmn))
  have low : Nat.clog 2 g≤ g := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ep := MainProof.ell_pos n
  have four : 4*ell n≤ w := (Nat.mul_le_mul_right (ell n) (show 4≤2*(64*(exponent+1)+33) by omega)).trans word
  have cap : n+1≤2^ell n := MainProof.lt_pow_ell n
  have big : 4*(n+1)<2^w := by
    calc
      4*(n+1)≤4*2^ell n := Nat.mul_le_mul_left _ cap
      _ = 2^(ell n+2) := by rw [Nat.pow_add,Nat.mul_comm]
      _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨f0,hash,slot,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedChildArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem trained_payload_end (σ m n : ℕ) (B : List Level) (i h : ℕ) (inside : i< h) :
    trainedPayloadStart σ m n B i+countPayloadBits σ m n i (lvl B i).c≤ trainedHeapBits σ m n B h := by
  change _≤ startBit _ h
  apply le_trans _ (startBit_mono (countRecordBits σ m n (trainedCounts B)) inside)
  simp only [trainedPayloadStart,startBit_succ,countRecordBits,trainedCounts,Nat.add_assoc]
  rfl

theorem trained_row_area (w σ m n : ℕ) (B : List Level) (h : ℕ) (pos : 0< w) :
    TrainedRowArea w (promotionHeapBase w σ m) (trainedHeapBits σ m n B h) (trainedParentArena w σ m n B h) := by
  let base:=promotionHeapBase w σ m
  let used:=trainedHeapBits σ m n B h
  let A:=trainedParentArena w σ m n B h
  have low : Finset.range 512⊆A:=Finset.subset_union_left.trans Finset.subset_union_left
  have region : guardedRecordArea base used w⊆A:=Finset.subset_union_right
  refine ⟨low,?_,?_,?_⟩
  · intro off inrange
    obtain ⟨a,b⟩:=record_guard_write (base:=base) pos inrange
    apply Finset.union_subset ((Finset.range_mono (by decide)).trans low)
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro (region a) (region b)
  · intro first last fitting
    apply Finset.union_subset ((Finset.range_mono (by decide)).trans low)
    intro addr valid
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp valid
    apply region
    have hi':= (packed_area_interval.mp (record_guard_write (base:=base) pos fitting).2).2
    exact packed_area_interval.mpr ⟨(Nat.le_add_right ..).trans lo,hi.trans_lt hi'⟩
  · intro lo hi upper addr inside
    exact low (Finset.mem_range.mpr ((Finset.mem_Ico.mp inside).2.trans_le upper))

end ExactPatternStream.ImplementationProof
end

/- Stage.PatternPassOpenBounds -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof GroupReader

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem open_root_end {σ m n start : ℕ} (L : Level) :
    groupRootOffset σ m n start L+slotBits (kCnt σ m) n+3≤ start+countPayloadBits σ m n L.i L.c:=by
  simp only [groupRootOffset,groupBankOffset,countPayloadBits]
  rw [Nat.add_mul,Nat.clog_of_two_le (by decide) (by omega : 2≤2*(L.c+2)),show (2*(L.c+2)+2-1)/2=L.c+2 by omega]
  omega

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedGroupOpenBounds -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem counted_group_open_bounds (k : ℕ) : ∃ W : ℕ, ∀ cw≥ W, ∀ {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let B:=seededBuild P T s
    let w:=cw*ell T.length
    ∀ h≤ topIndex B, ∀ i< h, GroupOpenBounds w σ P.length T.length (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) (lvl B i) (trainedParentArena w σ P.length T.length B h) := by
  obtain ⟨U,geometry⟩:=counted_child_bounds k
  let D:=2*(64*(k+1)+33)
  let E:=8*(64*(k+2)+2)
  refine ⟨U+D+E,?_⟩
  intro cw big σ P T s hm mn twice hn alphabet B w h ht i hi
  let L:=lvl B i
  let m:=P.length
  let n:=T.length
  let base:=promotionHeapBase w σ m
  let start:=trainedPayloadStart σ m n B i
  let bits:=trainedHeapBits σ m n B h
  let arena:=trainedParentArena w σ m n B h
  let root:=groupRootOffset σ m n start L
  let key:=start+countHashBits σ m L.i L.c
  change GroupOpenBounds w σ m n base start L arena
  have live:=hi.trans_le ht
  have dim : L.i=i:=(dimensions (seededF s) (rawStr P) (rawStr T) i live.le).1
  have lim:=geometry cw (by omega) P T s hm mn twice hn alphabet h ht i hi
  have raw:=emitted_child_word_bounds P T s hm mn twice hn alphabet (w:=w)
    (Nat.mul_le_mul_right _ (show D≤ cw by omega)) i live
  have alg : 1≤ σ:=(Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have positive : 0< bigL σ m:=by
    have l:=Nat.clog_pos (by decide : 1<2) (by dsimp [m];omega : 1< m+σ)
    unfold bigL;omega
  have room:=SeedRow.promoted_count_room (n:=n) P T s hm mn hn alg alphabet (w:=w)
    (Nat.mul_le_mul_right _ (show E≤ cw by omega)) live
  have area:=trained_row_area w σ m n B h lim.wordPos
  have cap:=trained_payload_end σ m n B i h hi
  have rend:=open_root_end (σ:=σ) (m:=m) (n:=n) (start:=start) L
  rw [dim] at rend
  change start+countPayloadBits σ m n i L.c≤ bits at cap
  have rootBound : root≤ start+countPayloadBits σ m n i L.c:=by
    change root+slotBits (kCnt σ m) n+3≤ _ at rend;omega
  have keyBound : key≤ bits:=by
    dsimp [key];rw [dim];simp only [countPayloadBits] at cap;omega
  have typed : CountedChildBounds w σ m n i base start L arena:=lim
  have longData (mode : hashB σ m<(L.c+2)*levelBits σ m L.i) :=
    typed.long (by simpa only [dim] using mode)
  have projection (mode : hashB σ m<(L.c+2)*levelBits σ m L.i) :=
    projection_workspace_fits (m:=m) alg hm B i (by change _<(L.c+2)*levelBits σ m i;rw [←dim];exact mode)
  refine ⟨lim.safe,positive,raw.1.trans_lt Nat.lt_two_pow_self,
    (by rw [dim];exact room),raw.2.1,lim.slot,rootBound.trans_lt typed.endBit,
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) rootBound) base) 1).trans_lt typed.endAddr,
    (Finset.range_mono (by decide)).trans area.low,area.word _ (rootBound.trans cap),area.word _ keyBound,
    (fun mode=> by rw [dim];exact (longData mode).1),?_,?_,
    (fun mode=> by rw [dim]; exact (longData mode).2.2)⟩
  · intro mode
    have space:=projection mode
    let q:=hashQ (hashB σ m)
    let d:=childProjectionDepth σ m i L.c
    change d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ countHashBits σ m i L.c at space
    rw [dim]
    change q*(2*d)≤ countHashBits σ m i L.c
    calc
      q*(2*d)=d*(2*q):=by ring
      _≤ d*(4*q+2):=Nat.mul_le_mul_left _ (by omega)
      _≤ _:=by omega
  · intro mode
    rw [dim];exact projection mode

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem solution (k : ℕ) : ∃ W : ℕ, ∀ cw≥ W, ∀ {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let B:=seededBuild P T s
    let w:=cw*ell T.length
    ∀ h≤ topIndex B, ∀ i< h, GroupOpenBounds w σ P.length T.length (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) (lvl B i) (trainedParentArena w σ P.length T.length B h) :=
  @ExactPatternStream.ImplementationProof.counted_group_open_bounds k
