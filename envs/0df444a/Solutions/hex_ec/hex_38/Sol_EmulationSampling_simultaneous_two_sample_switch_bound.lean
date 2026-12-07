-- Prove2me | solution 1 for EmulationSampling.simultaneous_two_sample_switch_bound
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T04:11:42.653203+00:00
-- url     : https://prove2.me/submissions/2c88fcb1-1ee7-4a2f-8d5c-c299190e88d7

import Mathlib
open scoped BigOperators
namespace EmulationSampling

/-- Summation by parts where test functions change only at adjacent cuts. -/
theorem sum_parts_range (k : ℕ) (b d : ℕ → ℝ) :
    (∑ i ∈ Finset.range (k+1), b i * d i) =
      b k * (∑ i ∈ Finset.range (k+1), d i) +
      ∑ j ∈ Finset.range k, (b j - b (j+1)) * (∑ i ∈ Finset.range (j+1), d i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i => b i * d i),
      Finset.sum_range_succ (fun i => d i),
      Finset.sum_range_succ (fun j => (b j - b (j+1)) *
        (∑ i ∈ Finset.range (j+1), d i)), ih]
    ring

def bit (a : Bool) : ℝ := if a = true then 1 else 0

@[simp] theorem abs_bit_sub (a b : Bool) :
    |bit a - bit b| = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [bit]

theorem switch_bound_range (k : ℕ) (b : ℕ → Bool) (d : ℕ → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hzero : ∑ i ∈ Finset.range (k+1), d i = 0)
    (hprefix : ∀ j < k, |∑ i ∈ Finset.range (j+1), d i| ≤ ε) :
    |∑ i ∈ Finset.range (k+1), bit (b i) * d i| ≤
      (((Finset.range k).filter (fun j => b j ≠ b (j+1))).card : ℝ) * ε := by
  rw [sum_parts_range, hzero, mul_zero, zero_add]
  calc
    _ ≤ ∑ j ∈ Finset.range k,
      |(bit (b j) - bit (b (j+1))) * (∑ i ∈ Finset.range (j+1), d i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range k, (if b j ≠ b (j+1) then 1 else 0) * ε := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_bit_sub]
      exact mul_le_mul_of_nonneg_left (hprefix j (Finset.mem_range.mp hj)) (by split <;> positivity)
    _ = _ := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

#print axioms sum_parts_range
#print axioms switch_bound_range
end EmulationSampling

namespace EmulationSampling
open scoped BigOperators

noncomputable def prefixCut {k : ℕ} (j : Fin k) : Finset (Fin (k+1)) :=
  Finset.univ.filter fun i => i.val ≤ j.val

def switchCount {k : ℕ} (a : Fin (k+1) → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin k => a j.castSucc ≠ a j.succ).card

theorem finite_switch_bound {k : ℕ} (a : Fin (k+1) → Bool) (d : Fin (k+1) → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hd : ∑ i, d i = 0)
    (hprefix : ∀ j : Fin k, |∑ i ∈ prefixCut j, d i| ≤ ε) :
    |∑ i, bit (a i)*d i| ≤ (switchCount a : ℝ)*ε := by
  let A (i : ℕ) := if hi : i < k+1 then a ⟨i,hi⟩ else false
  let D (i : ℕ) := if hi : i < k+1 then d ⟨i,hi⟩ else 0
  have Ad (i : Fin (k+1)) : A i.val = a i := dif_pos i.isLt
  have Dd (i : Fin (k+1)) : D i.val = d i := dif_pos i.isLt
  have hs : ∑ i ∈ Finset.range (k+1), D i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [Dd] using hd
  have pt (j : ℕ) (hj : j < k) :
      ∑ i ∈ Finset.range (j+1), D i = ∑ i ∈ prefixCut (⟨j,hj⟩ : Fin k), d i := by
    have H : ∑ i ∈ Finset.range (j+1), D i =
        ∑ i ∈ Finset.range (k+1), if i ≤ j then D i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [H, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_filter]
    simp only [Dd, prefixCut, Fin.val_mk]
  have hw (j : Fin k) : (A j.val ≠ A (j.val+1)) = (a j.castSucc ≠ a j.succ) := by
    have H1 := Ad j.castSucc
    have H2 := Ad j.succ
    simpa only [Fin.val_castSucc,Fin.val_succ] using congrArg₂ (· ≠ ·) H1 H2
  have hc : (((Finset.range k).filter (fun j => A j ≠ A (j+1))).card : ℝ) =
      (switchCount a : ℝ) := by
    calc
      _ = ∑ j ∈ Finset.range k, if A j ≠ A (j+1) then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = ∑ j : Fin k, if A j.val ≠ A (j.val+1) then (1 : ℝ) else 0 := by
        exact Finset.sum_range (fun j => if A j ≠ A (j+1) then (1:ℝ) else 0)
      _ = _ := by
        simp only [hw, ← Finset.sum_filter]
        simp [switchCount]
  have E := switch_bound_range k A D ε hε hs (fun j hj => by rw [pt j hj]; exact hprefix ⟨j,hj⟩)
  rw [hc, ← Fin.sum_univ_eq_sum_range] at E
  simpa only [Ad,Dd] using E

theorem exists_bad_cut {k : ℕ} (d : Fin (k+1) → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hd : ∑ i, d i = 0)
    (hbad : ∃ a : Fin (k+1) → Bool, (switchCount a : ℝ)*ε < |∑ i, bit (a i)*d i|) :
    ∃ j : Fin k, ε < |∑ i ∈ prefixCut j, d i| := by
  by_contra! h
  obtain ⟨a,ha⟩ := hbad
  exact (not_lt_of_ge (finite_switch_bound a d ε hε hd h)) ha

#print axioms finite_switch_bound
#print axioms exists_bad_cut
end EmulationSampling

namespace EmulationSampling
open scoped BigOperators
open Classical

theorem cast_card_filter {T : Type*} (s : Finset T) (P : T → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ j ∈ s, if P j then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

noncomputable def cutFreq {m k : ℕ} (x : Fin m → Fin (k+1)) (A : Finset (Fin (k+1))) : ℝ :=
  ((Finset.univ.filter (fun j => x j ∈ A)).card : ℝ) / (m : ℝ)

noncomputable def pointFreq {m k : ℕ} (x : Fin m → Fin (k+1)) (i : Fin (k+1)) : ℝ :=
  (∑ j, if x j = i then 1 else 0) / (m : ℝ)

theorem sum_pointFreq_on_cut {m k : ℕ} (x : Fin m → Fin (k+1)) (A : Finset (Fin (k+1))) :
    (∑ i ∈ A, pointFreq x i) = cutFreq x A := by
  unfold pointFreq cutFreq
  rw [← Finset.sum_div, cast_card_filter, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [eq_comm]

theorem cutFreq_univ {m k : ℕ} (hm : 0 < m) (x : Fin m → Fin (k+1)) :
    cutFreq x Finset.univ = 1 := by
  unfold cutFreq
  simp [Nat.ne_of_gt hm]

noncomputable def pointError {N M k : ℕ} (p q : Fin (k+1) → ℝ)
    (x : Fin N → Fin (k+1)) (y : Fin M → Fin (k+1)) (i : Fin (k+1)) : ℝ :=
  (pointFreq x i - pointFreq y i) - (p i - q i)

theorem sum_pointError_on_cut {N M k : ℕ} (p q : Fin (k+1) → ℝ)
    (x : Fin N → Fin (k+1)) (y : Fin M → Fin (k+1)) (A : Finset (Fin (k+1))) :
    (∑ i ∈ A, pointError p q x y i) =
      (cutFreq x A - cutFreq y A) - ∑ i ∈ A, (p i - q i) := by
  simp only [pointError, Finset.sum_sub_distrib, sum_pointFreq_on_cut]

theorem sum_pointError_zero {N M k : ℕ} (hN : 0 < N) (hM : 0 < M) (p q : Fin (k+1) → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (x : Fin N → Fin (k+1)) (y : Fin M → Fin (k+1)) :
    (∑ i, pointError p q x y i) = 0 := by
  rw [sum_pointError_on_cut, cutFreq_univ hN,cutFreq_univ hM,Finset.sum_sub_distrib,hp,hq]
  norm_num

theorem sum_bit_filter {k : ℕ} (a : Fin (k+1) → Bool) (f : Fin (k+1) → ℝ) :
    (∑ i, bit (a i)*f i) = ∑ i ∈ Finset.univ.filter (fun i => a i = true), f i := by
  simp [Finset.sum_filter, bit, ite_mul]

/-- A finite nonnegative weighted union bound stated without measure theory. -/
theorem finite_weighted_union {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
    (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y) (P : J → X → Y → Prop) :
    (∑ x, ∑ y, if ∃ j, P j x y then w x y else 0) ≤
      ∑ j, ∑ x, ∑ y, if P j x y then w x y else 0 := by
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y hy
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    have H : (if P j x y then w x y else 0) ≤
        ∑ i : J, if P i x y then w x y else 0 :=
      Finset.single_le_sum (f := fun i : J => if P i x y then w x y else 0) (fun i hi => by split <;> simp [hw]) (Finset.mem_univ j)
    simpa only [hj, if_true] using H
  · exact Finset.sum_nonneg (fun i hi => by split <;> simp [hw])

#print axioms sum_pointFreq_on_cut
#print axioms sum_pointError_zero
#print axioms finite_weighted_union
end EmulationSampling

namespace EmulationSampling
open scoped BigOperators
open Classical

noncomputable def sampleWeight {N M k : ℕ} (p q : Fin (k+1) → ℝ)
    (x : Fin N → Fin (k+1)) (y : Fin M → Fin (k+1)) : ℝ :=
  (∏ j, p (x j)) * (∏ j, q (y j))

noncomputable def cutError {N M k : ℕ} (p q : Fin (k+1) → ℝ)
    (x : Fin N → Fin (k+1)) (y : Fin M → Fin (k+1)) (A : Finset (Fin (k+1))) : ℝ :=
  (cutFreq x A - cutFreq y A) - ∑ i ∈ A, (p i - q i)

def readoutCut {k : ℕ} (a : Fin (k+1) → Bool) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => a i = true)

theorem simultaneous_from_one_cut {N M k : ℕ} (hN : 0 < N) (hM : 0 < M)
    (p q : Fin (k+1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) (ε : ℝ) (hε : 0 < ε) (K : ℝ)
    (fixed : ∀ A : Finset (Fin (k+1)),
      (∑ x : Fin N → Fin (k+1), ∑ y : Fin M → Fin (k+1),
        if ε < |cutError p q x y A| then sampleWeight p q x y else 0) ≤ K) :
    (∑ x : Fin N → Fin (k+1), ∑ y : Fin M → Fin (k+1),
      if ∃ a : Fin (k+1) → Bool, (switchCount a : ℝ)*ε < |cutError p q x y (readoutCut a)|
      then sampleWeight p q x y else 0) ≤ (k : ℝ)*K := by
  let X := Fin N → Fin (k+1)
  let Y := Fin M → Fin (k+1)
  let P (j : Fin k) (x : X) (y : Y) := ε < |cutError p q x y (prefixCut j)|
  have hnon (x : X) (y : Y) : 0 ≤ sampleWeight p q x y :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => hp (x i))) (Finset.prod_nonneg (fun i _ => hq (y i)))
  have hb (x : X) (y : Y) :
      (∃ a : Fin (k+1) → Bool, (switchCount a : ℝ)*ε < |cutError p q x y (readoutCut a)|) →
      ∃ j : Fin k, P j x y := by
    rintro ⟨a,ha⟩
    change (switchCount a : ℝ)*ε < |(cutFreq x (readoutCut a) - cutFreq y (readoutCut a)) -
      ∑ i ∈ readoutCut a, (p i - q i)| at ha
    rw [← sum_pointError_on_cut p q x y (readoutCut a)] at ha
    change (switchCount a : ℝ)*ε <
      |∑ i ∈ Finset.univ.filter (fun i => a i = true), pointError p q x y i| at ha
    rw [← sum_bit_filter] at ha
    obtain ⟨j,hj⟩ := exists_bad_cut (pointError p q x y) ε hε.le
      (sum_pointError_zero hN hM p q hpsum hqsum x y) ⟨a,ha⟩
    rw [sum_pointError_on_cut] at hj
    exact ⟨j,hj⟩
  calc
    _ ≤ ∑ x : X, ∑ y : Y, if ∃ j : Fin k, P j x y then sampleWeight p q x y else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : ∃ a : Fin (k+1) → Bool, (switchCount a : ℝ)*ε <
          |cutError p q x y (readoutCut a)|
      · rw [if_pos h, if_pos (hb x y h)]
      · rw [if_neg h]
        split <;> simp [hnon]
    _ ≤ ∑ j : Fin k, ∑ x : X, ∑ y : Y, if P j x y then sampleWeight p q x y else 0 :=
      by
        have H := finite_weighted_union (sampleWeight p q) hnon P
        convert H using 1
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        by_cases hb : ∃ j : Fin k, P j x y <;> simp [hb]
    _ ≤ ∑ _ : Fin k, K := by
      apply Finset.sum_le_sum
      intro j hj
      exact fixed (prefixCut j)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms simultaneous_from_one_cut
end EmulationSampling
namespace EmulationSampling
open scoped BigOperators
open Classical

def FixedCutClaim {k N M : ℕ} (p q : Fin (k+1) → ℝ) (ε : ℝ) : Prop :=
  ∀ A : Finset (Fin (k+1)),
    (∑ x : Fin N → Fin (k+1), ∑ y : Fin M → Fin (k+1),
      if ε < |cutError p q x y A| then sampleWeight p q x y else 0) ≤
    2 * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ)))

end EmulationSampling

namespace EmulationSampling
theorem exact_reduction_from_one_cut (k N M : Nat) (hN : 0 < N) (hM : 0 < M)
    (p q : Fin (k + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) (ε : ℝ) (hε : 0 < ε)
    (fixed : FixedCutClaim (N := N) (M := M) p q ε) :
    let switches (a : Fin (k + 1) → Bool) := (Finset.univ.filter
      (fun j : Fin k => a j.castSucc ≠ a j.succ)).card
    let freq {m : Nat} (x : Fin m → Fin (k + 1)) (a : Fin (k + 1) → Bool) : ℝ :=
      ((Finset.univ.filter (fun j => a (x j) = true)).card : ℝ) / (m : ℝ)
    let gap (a : Fin (k + 1) → Bool) :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => a i = true), (p i - q i)
    (∑ x : Fin N → Fin (k + 1), ∑ y : Fin M → Fin (k + 1),
      if ∃ a : Fin (k + 1) → Bool,
          (switches a : ℝ) * ε < |(freq x a - freq y a) - gap a| then
        (∏ j, p (x j)) * (∏ j, q (y j)) else 0) ≤
      2 * (k : ℝ) * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ))) := by
  have freqEq {m : ℕ} (x : Fin m → Fin (k+1)) (a : Fin (k+1) → Bool) :
      cutFreq x (readoutCut a) =
        ((Finset.univ.filter (fun j => a (x j) = true)).card : ℝ) / (m : ℝ) := by
    simp [cutFreq,readoutCut]
  dsimp only
  have H := simultaneous_from_one_cut hN hM p q hp hq hpsum hqsum ε hε _ fixed
  calc
    _ ≤ (∑ x : Fin N → Fin (k+1), ∑ y : Fin M → Fin (k+1),
        if ∃ a : Fin (k+1) → Bool, (switchCount a : ℝ)*ε < |cutError p q x y (readoutCut a)|
        then sampleWeight p q x y else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      by_cases h : ∃ a : Fin (k+1) → Bool, (switchCount a : ℝ)*ε <
          |cutError p q x y (readoutCut a)|
      · have hu := h
        simp only [switchCount, cutError] at hu
        simp only [freqEq] at hu
        simp only [readoutCut] at hu
        simp only [if_pos h, if_pos hu, sampleWeight, le_refl]
      · have hu := h
        simp only [switchCount, cutError] at hu
        simp only [freqEq] at hu
        simp only [readoutCut] at hu
        simp only [if_neg h, if_neg hu, le_refl]
    _ ≤ (k : ℝ) * (2 * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ)))) := H
    _ = _ := by ring

#print axioms exact_reduction_from_one_cut

end EmulationSampling
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open Classical
noncomputable section
namespace EmulationSampling.FixedCut

variable {k N M : ℕ}

-- A finite law on the ordered alphabet, equipped with its discrete measurable space.
def atomLaw (p : Fin (k+1) → ℝ) : Measure (Fin (k+1)) :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

theorem atomLaw_singleton (p : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    atomLaw p {i} = ENNReal.ofReal (p i) := by
  unfold atomLaw
  rw [Measure.finsetSum_apply _ _ {i}]
  simp [Measure.smul_apply, Measure.dirac_apply', Pi.single_apply, eq_comm]

theorem atomLaw_probability (p : Fin (k+1) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : IsProbabilityMeasure (atomLaw p) := by
  constructor
  unfold atomLaw
  rw [Measure.finsetSum_apply _ _ Set.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hs, ENNReal.ofReal_one]

def indicator (A : Finset (Fin (k+1))) (i : Fin (k+1)) : ℝ := if i ∈ A then 1 else 0

def cutMass (A : Finset (Fin (k+1))) (p : Fin (k+1) → ℝ) : ℝ := ∑ i ∈ A, p i

theorem atomLaw_mean (A : Finset (Fin (k+1))) (p : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (∫ i, indicator A i ∂atomLaw p) = cutMass A p := by
  let := atomLaw_probability p hp hs
  rw [integral_fintype (Integrable.of_finite (μ := atomLaw p) (f := indicator A))]
  simp only [measureReal_def, atomLaw_singleton, ENNReal.toReal_ofReal (hp _), smul_eq_mul,
    indicator, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  simp [cutMass]

def coordParam (p q : Fin (k+1) → ℝ) : Fin N ⊕ Fin M → Fin (k+1) → ℝ := Sum.elim (fun _ => p) (fun _ => q)
def coordScale (N M : ℕ) : Fin N ⊕ Fin M → ℝ := Sum.elim (fun _ => 1 / (N : ℝ)) (fun _ => -(1 / (M : ℝ)))

def jointLaw (N M : ℕ) (p q : Fin (k+1) → ℝ) : Measure ((Fin N ⊕ Fin M) → Fin (k+1)) :=
  Measure.pi (fun i => atomLaw (coordParam p q i))

def signedCoord (A : Finset (Fin (k+1))) (p q : Fin (k+1) → ℝ) (sgn : ℝ)
    (i : Fin N ⊕ Fin M) (z : (Fin N ⊕ Fin M) → Fin (k+1)) : ℝ :=
  (sgn * coordScale N M i) * (indicator A (z i) - cutMass A (coordParam p q i))

theorem signed_tail (A : Finset (Fin (k+1))) (p q : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)
    (hN : 0 < N) (hM : 0 < M) (ε : ℝ) (hε : 0 ≤ ε) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (jointLaw N M p q).real {z | ε ≤ ∑ i, signedCoord A p q sgn i z} ≤
      Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ))) := by
  let P : Fin N ⊕ Fin M → Fin (k+1) → ℝ := coordParam p q
  have hn : ∀ i j, 0 ≤ P i j := by intro i; cases i <;> simpa [P, coordParam]
  have hs : ∀ i, ∑ j, P i j = 1 := by intro i; cases i <;> simpa [P, coordParam]
  let (i : Fin N ⊕ Fin M) : IsProbabilityMeasure (atomLaw (P i)) := atomLaw_probability _ (hn i) (hs i)
  let μ : Measure ((Fin N ⊕ Fin M) → Fin (k+1)) := Measure.pi (fun i => atomLaw (P i))
  have hind : iIndepFun (signedCoord A p q sgn) μ := by
    apply iIndepFun_pi (X := fun i a => (sgn * coordScale N M i) * (indicator A a - cutMass A (P i)))
    intro i
    exact (measurable_of_countable _).aemeasurable
  have hmean (i : Fin N ⊕ Fin M) : (∫ z, indicator A (z i) ∂μ) = cutMass A (P i) := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_of_countable (indicator A)).aestronglyMeasurable,
      (measurePreserving_eval (fun i => atomLaw (P i)) i).map_eq]
    exact atomLaw_mean A _ (hn i) (hs i)
  let c (i : Fin N ⊕ Fin M) : ℝ≥0 := ⟨(sgn * coordScale N M i)^2, sq_nonneg _⟩ * (1/4)
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin N ⊕ Fin M)), HasSubgaussianMGF (signedCoord A p q sgn i) (c i) μ := by
    intro i _
    have hb := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := fun z => indicator A (z i)) (a := 0) (b := 1)
      (measurable_of_countable _).aemeasurable (ae_of_all _ fun z => by unfold indicator; split_ifs <;> norm_num)
    rw [hmean] at hb
    have hb' : HasSubgaussianMGF (fun z => indicator A (z i) - cutMass A (P i)) (1/4 : ℝ≥0) μ := by
      convert hb using 1; norm_num
    exact hb'.const_mul (sgn * coordScale N M i)
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hc hε
  change μ.real _ ≤ _
  convert ht using 2
  push_cast
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hcval (i : Fin N ⊕ Fin M) : (c i : ℝ) = (coordScale N M i)^2 * (1/4) := by
    change (sgn * coordScale N M i)^2 * (1/4) = _
    rw [mul_pow, hsgn2, one_mul]
  simp only [hcval, Fintype.sum_sum_type, coordScale, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have he : 2 * ((N : ℝ) * ((1 / (N : ℝ)) ^ 2 * (1 / 4)) + (M : ℝ) * ((-(1 / (M : ℝ))) ^ 2 * (1 / 4))) =
      (1 / (N : ℝ) + 1 / (M : ℝ)) / 2 := by field_simp; ring
  rw [he, div_div_eq_mul_div]
  ring

theorem jointLaw_probability (p q : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) :
    IsProbabilityMeasure (jointLaw N M p q) := by
  unfold jointLaw
  let (i : Fin N ⊕ Fin M) : IsProbabilityMeasure (atomLaw (coordParam p q i)) := by
    cases i
    · exact atomLaw_probability p hp hps
    · exact atomLaw_probability q hq hqs
  infer_instance

def empirical {n : ℕ} (A : Finset (Fin (k+1))) (x : Fin n → Fin (k+1)) : ℝ :=
  ((Finset.univ.filter (fun j => x j ∈ A)).card : ℝ) / (n : ℝ)

theorem empirical_eq_sum {n : ℕ} (A : Finset (Fin (k+1))) (x : Fin n → Fin (k+1)) :
    empirical A x = (∑ j, indicator A (x j)) / (n : ℝ) := by
  unfold empirical indicator
  rw [← Finset.sum_filter]
  simp

theorem signed_sum (A : Finset (Fin (k+1))) (p q : Fin (k+1) → ℝ)
    (hN : 0 < N) (hM : 0 < M) (sgn : ℝ) (z : (Fin N ⊕ Fin M) → Fin (k+1)) :
    (∑ i, signedCoord A p q sgn i z) = sgn * ((empirical A (z ∘ Sum.inl) -
      empirical A (z ∘ Sum.inr)) - (cutMass A p - cutMass A q)) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [signedCoord, Fintype.sum_sum_type, coordScale, coordParam, Sum.elim_inl, Sum.elim_inr,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, empirical_eq_sum, Function.comp_apply]
  field_simp
  ring

theorem joint_abs_tail (A : Finset (Fin (k+1))) (p q : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)
    (hN : 0 < N) (hM : 0 < M) (ε : ℝ) (hε : 0 ≤ ε) :
    (jointLaw N M p q).real {z | ε < |(empirical A (z ∘ Sum.inl) - empirical A (z ∘ Sum.inr)) -
      (cutMass A p - cutMass A q)|} ≤
        2 * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ))) := by
  let := jointLaw_probability (N := N) (M := M) p q hp hq hps hqs
  have hsub : {z : (Fin N ⊕ Fin M) → Fin (k+1) | ε < |(empirical A (z ∘ Sum.inl) - empirical A (z ∘ Sum.inr)) - (cutMass A p - cutMass A q)|} ⊆
      {z | ε ≤ ∑ i, signedCoord A p q 1 i z} ∪ {z | ε ≤ ∑ i, signedCoord A p q (-1) i z} := by
    intro z hz
    simp only [Set.mem_setOf_eq, Set.mem_union, signed_sum A p q hN hM, one_mul, neg_one_mul]
    exact (le_abs.mp (le_of_lt hz))
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ _ := by
      have h1 := signed_tail (N := N) (M := M) A p q hp hq hps hqs hN hM ε hε 1 (Or.inl rfl)
      have h2 := signed_tail (N := N) (M := M) A p q hp hq hps hqs hN hM ε hε (-1) (Or.inr rfl)
      simpa only [two_mul] using add_le_add h1 h2

theorem jointLaw_singleton_real (p q : Fin (k+1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)
    (z : (Fin N ⊕ Fin M) → Fin (k+1)) :
    (jointLaw N M p q).real {z} = (∏ j : Fin N, p (z (Sum.inl j))) * (∏ j : Fin M, q (z (Sum.inr j))) := by
  let (i : Fin N ⊕ Fin M) : IsProbabilityMeasure (atomLaw (coordParam p q i)) := by
    cases i
    · exact atomLaw_probability p hp hps
    · exact atomLaw_probability q hq hqs
  unfold jointLaw
  rw [measureReal_def, Measure.pi_singleton]
  simp only [atomLaw_singleton, ENNReal.toReal_mul, ENNReal.toReal_prod, Fintype.prod_sum_type, coordParam, Sum.elim_inl,
    Sum.elim_inr, ENNReal.toReal_ofReal (hp _), ENNReal.toReal_ofReal (hq _)]

theorem jointLaw_event (p q : Fin (k+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)
    (E : (Fin N → Fin (k+1)) → (Fin M → Fin (k+1)) → Prop) :
    (jointLaw N M p q).real {z | E (z ∘ Sum.inl) (z ∘ Sum.inr)} =
      ∑ x : Fin N → Fin (k+1), ∑ y : Fin M → Fin (k+1),
        if E x y then (∏ j, p (x j)) * (∏ j, q (y j)) else 0 := by
  let := jointLaw_probability (N := N) (M := M) p q hp hq hps hqs
  let S : Finset ((Fin N ⊕ Fin M) → Fin (k+1)) := Finset.univ.filter (fun z => E (z ∘ Sum.inl) (z ∘ Sum.inr))
  have hS : (S : Set ((Fin N ⊕ Fin M) → Fin (k+1))) = {z | E (z ∘ Sum.inl) (z ∘ Sum.inr)} := by ext z; simp [S]
  rw [← hS, ← sum_measureReal_singleton S]
  simp only [jointLaw_singleton_real p q hp hq hps hqs, S, Finset.sum_filter]
  let e := Equiv.sumArrowEquivProdArrow (Fin N) (Fin M) (Fin (k+1))
  let f : (Fin N → Fin (k+1)) × (Fin M → Fin (k+1)) → ℝ := fun xy =>
    if E xy.1 xy.2 then (∏ j, p (xy.1 j)) * (∏ j, q (xy.2 j)) else 0
  change (∑ z, f (e z)) = _
  rw [e.sum_comp f, Fintype.sum_prod_type]

/-- Exact nested real finite sums: fixed-set, independent two-sample Hoeffding. -/
theorem fixed_cut_hoeffding (k N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (p q : Fin (k+1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1) (ε : ℝ) (hε : 0 < ε) (A : Finset (Fin (k+1))) :
    (∑ x : Fin N → Fin (k+1), ∑ y : Fin M → Fin (k+1),
      if ε < |(empirical A x - empirical A y) - (cutMass A p - cutMass A q)| then
        (∏ j, p (x j)) * (∏ j, q (y j)) else 0) ≤
      2 * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ))) := by
  rw [← jointLaw_event p q hp hq hps hqs (fun x y => ε < |(empirical A x - empirical A y) - (cutMass A p - cutMass A q)|)]
  exact joint_abs_tail A p q hp hq hps hqs hN hM ε hε.le

end EmulationSampling.FixedCut
#print axioms EmulationSampling.FixedCut.atomLaw_mean
#print axioms EmulationSampling.FixedCut.signed_tail
#print axioms EmulationSampling.FixedCut.joint_abs_tail
#print axioms EmulationSampling.FixedCut.jointLaw_event
#print axioms EmulationSampling.FixedCut.fixed_cut_hoeffding


open scoped BigOperators Classical
theorem solution (k N M : Nat) (hN : 0 < N) (hM : 0 < M)
    (p q : Fin (k + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) (ε : ℝ) (hε : 0 < ε) :
    let switches (a : Fin (k + 1) → Bool) := (Finset.univ.filter
      (fun j : Fin k => a j.castSucc ≠ a j.succ)).card
    let freq {m : Nat} (x : Fin m → Fin (k + 1)) (a : Fin (k + 1) → Bool) : ℝ :=
      ((Finset.univ.filter (fun j => a (x j) = true)).card : ℝ) / (m : ℝ)
    let gap (a : Fin (k + 1) → Bool) :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => a i = true), (p i - q i)
    (∑ x : Fin N → Fin (k + 1), ∑ y : Fin M → Fin (k + 1),
      if ∃ a : Fin (k + 1) → Bool,
          (switches a : ℝ) * ε < |(freq x a - freq y a) - gap a| then
        (∏ j, p (x j)) * (∏ j, q (y j)) else 0) ≤
      2 * (k : ℝ) * Real.exp (-(2 * ε ^ 2) / (1 / (N : ℝ) + 1 / (M : ℝ))) := by
  apply EmulationSampling.exact_reduction_from_one_cut k N M hN hM p q hp hq hpsum hqsum ε hε
  intro A
  have H := EmulationSampling.FixedCut.fixed_cut_hoeffding k N M hN hM p q hp hq hpsum hqsum ε hε A
  refine le_trans ?_ H
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  have E : EmulationSampling.cutError p q x y A =
      ((EmulationSampling.FixedCut.empirical A x - EmulationSampling.FixedCut.empirical A y) -
        (EmulationSampling.FixedCut.cutMass A p - EmulationSampling.FixedCut.cutMass A q)) := by
    simp only [EmulationSampling.cutError, EmulationSampling.cutFreq,
      EmulationSampling.FixedCut.empirical, EmulationSampling.FixedCut.cutMass, Finset.sum_sub_distrib]
  by_cases h : ε < |EmulationSampling.cutError p q x y A|
  · have hh : ε < |(EmulationSampling.FixedCut.empirical A x - EmulationSampling.FixedCut.empirical A y) -
        (EmulationSampling.FixedCut.cutMass A p - EmulationSampling.FixedCut.cutMass A q)| := by
      rwa [← E]
    simp only [if_pos h, if_pos hh, EmulationSampling.sampleWeight, le_refl]
  · have hh : ¬ ε < |(EmulationSampling.FixedCut.empirical A x - EmulationSampling.FixedCut.empirical A y) -
        (EmulationSampling.FixedCut.cutMass A p - EmulationSampling.FixedCut.cutMass A q)| := by
      rwa [← E]
    simp only [if_neg h, if_neg hh, le_refl]

#print axioms solution
