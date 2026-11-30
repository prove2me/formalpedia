-- Prove2me | solution 1 for ProcessingNetworks.MArP.proposition_E_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:11:38.690926+00:00
-- url     : https://prove2.me/submissions/7576affc-451c-4172-b0f3-60adf899fba2

import Mathlib
import Definitions.hex_f9.hex_f4.Def_ProcessingNetworks_Stability_StabilityConditions
import Definitions.hex_40.hex_b7.Def_ProcessingNetworks_MArP_IsUniformlyIntegrable
import Definitions.hex_7f.hex_50.Def_ProcessingNetworks_MArP_arrivalProcess
import Definitions.hex_77.hex_4c.Def_ProcessingNetworks_MArP_arrivalRate

section
namespace ProcessingNetworks.MArP.E7.F1
section

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace M1

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def wt (P : Matrix X X ℝ) (ν : X → ℝ) (n : ℕ) (xs : Fin (n + 1) → X) : ℝ :=
  ν (xs 0) * ∏ i : Fin n, P (xs i.castSucc) (xs i.succ)

def pathS (h : X → X → ℝ) (n : ℕ) (xs : Fin (n + 1) → X) : ℝ :=
  ∑ k : Fin n, h (xs k.castSucc) (xs k.succ)

lemma wt_snoc (P : Matrix X X ℝ) (ν : X → ℝ) (n : ℕ) (xs : Fin (n + 1) → X) (y : X) :
    wt P ν (n + 1) (Fin.snoc xs y : Fin (n + 2) → X) = wt P ν n xs * P (xs (Fin.last n)) y := by
  unfold wt
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc xs y : Fin (n + 2) → X) 0 = xs 0 := by
    simp
  rw [h0]
  have h1 : ∀ i : Fin n, P ((Fin.snoc xs y : Fin (n + 2) → X) i.castSucc.castSucc)
      ((Fin.snoc xs y : Fin (n + 2) → X) i.castSucc.succ) = P (xs i.castSucc) (xs i.succ) := by
    intro i
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h2 : P ((Fin.snoc xs y : Fin (n + 2) → X) (Fin.last n).castSucc)
      ((Fin.snoc xs y : Fin (n + 2) → X) (Fin.last n).succ) = P (xs (Fin.last n)) y := by
    rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  simp only [h1, h2]
  ring

lemma sum_snoc {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 2) → X) → M) :
    ∑ xs : Fin (n + 2) → X, F xs =
      ∑ xs : Fin (n + 1) → X, ∑ y : X, F (Fin.snoc xs y) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => X)).sum_comp]
  rw [Fintype.sum_prod_type_right]
  rfl

lemma pathS_snoc (h : X → X → ℝ) (n : ℕ) (xs : Fin (n + 1) → X) (y : X) :
    pathS h (n + 1) (Fin.snoc xs y : Fin (n + 2) → X) = pathS h n xs + h (xs (Fin.last n)) y := by
  unfold pathS
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

noncomputable def EE (P : Matrix X X ℝ) (ν : X → ℝ) (n : ℕ) (G : (Fin (n + 1) → X) → ℝ) : ℝ :=
  ∑ xs : Fin (n + 1) → X, wt P ν n xs * G xs

lemma EE_succ (P : Matrix X X ℝ) (ν : X → ℝ) (n : ℕ) (F : (Fin (n + 2) → X) → ℝ) :
    EE P ν (n + 1) F = ∑ xs : Fin (n + 1) → X, wt P ν n xs *
      ∑ y : X, P (xs (Fin.last n)) y * F (Fin.snoc xs y) := by
  unfold EE
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [wt_snoc]; ring

lemma wt_nonneg (P : Matrix X X ℝ) (ν : X → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hν : ∀ x, 0 ≤ ν x)
    (n : ℕ) (xs : Fin (n + 1) → X) : 0 ≤ wt P ν n xs :=
  mul_nonneg (hν _) (Finset.prod_nonneg fun i _ => hP _ _)

lemma EE_mono (P : Matrix X X ℝ) (ν : X → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hν : ∀ x, 0 ≤ ν x)
    (n : ℕ) {F G : (Fin (n + 1) → X) → ℝ} (hFG : ∀ xs, F xs ≤ G xs) :
    EE P ν n F ≤ EE P ν n G :=
  Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left (hFG xs) (wt_nonneg P ν hP hν n xs)

lemma EE_one (P : Matrix X X ℝ) (ν : X → ℝ) (hrow : ∀ x, ∑ y, P x y = 1)
    (hν1 : ∑ x, ν x = 1) (n : ℕ) : EE P ν n (fun _ => 1) = 1 := by
  induction n with
  | zero =>
    unfold EE wt
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [← hν1]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) _ _ (fun x => by simp)
  | succ n ih =>
    rw [EE_succ]
    simp only [mul_one, hrow]
    simpa [EE] using ih

lemma EE_const (P : Matrix X X ℝ) (ν : X → ℝ) (hrow : ∀ x, ∑ y, P x y = 1)
    (hν1 : ∑ x, ν x = 1) (n : ℕ) (c : ℝ) : EE P ν n (fun _ => c) = c := by
  have := EE_one P ν hrow hν1 n
  unfold EE at this ⊢
  simp only [← Finset.sum_mul, mul_comm _ c, ← Finset.mul_sum] at this ⊢
  have h1 : ∑ i : Fin (n + 1) → X, wt P ν n i = 1 := by simpa using this
  rw [h1, mul_one]

lemma EE_add (P : Matrix X X ℝ) (ν : X → ℝ) (n : ℕ) (F G : (Fin (n + 1) → X) → ℝ) :
    EE P ν n (fun xs => F xs + G xs) = EE P ν n F + EE P ν n G := by
  unfold EE; simp [mul_add, Finset.sum_add_distrib]

lemma EE_smul (P : Matrix X X ℝ) (ν : X → ℝ) (n : ℕ) (c : ℝ) (F : (Fin (n + 1) → X) → ℝ) :
    EE P ν n (fun xs => c * F xs) = c * EE P ν n F := by
  unfold EE; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xs _ => ?_; ring

noncomputable def aj (P : Matrix X X ℝ) (h : X → X → ℝ) (j : ℕ) (x : X) : ℝ :=
  ∑ y, P x y * h x y ^ j

lemma aj_abs_le (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (h : X → X → ℝ) (B : ℝ) (hB : ∀ x y, |h x y| ≤ B) (j : ℕ) (x : X) :
    |aj P h j x| ≤ B ^ j := by
  unfold aj
  calc |∑ y, P x y * h x y ^ j| ≤ ∑ y, |P x y * h x y ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, P x y * B ^ j := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hP x y), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB x y) j) (hP x y)
    _ = B ^ j := by rw [← Finset.sum_mul, hrow, one_mul]

lemma inner2 (P : Matrix X X ℝ) (hrow : ∀ x, ∑ y, P x y = 1) (h : X → X → ℝ)
    (hh : ∀ x, ∑ y, P x y * h x y = 0) (x : X) (s : ℝ) :
    ∑ y, P x y * (s + h x y) ^ 2 = s ^ 2 + aj P h 2 x := by
  have : ∀ y, P x y * (s + h x y) ^ 2 =
      s ^ 2 * P x y + 2 * s * (P x y * h x y) + P x y * h x y ^ 2 := fun y => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hrow, hh, aj]
  ring

lemma inner4 (P : Matrix X X ℝ) (hrow : ∀ x, ∑ y, P x y = 1) (h : X → X → ℝ)
    (hh : ∀ x, ∑ y, P x y * h x y = 0) (x : X) (s : ℝ) :
    ∑ y, P x y * (s + h x y) ^ 4 =
      s ^ 4 + 6 * s ^ 2 * aj P h 2 x + 4 * s * aj P h 3 x + aj P h 4 x := by
  have : ∀ y, P x y * (s + h x y) ^ 4 =
      s ^ 4 * P x y + 4 * s ^ 3 * (P x y * h x y) + 6 * s ^ 2 * (P x y * h x y ^ 2)
        + 4 * s * (P x y * h x y ^ 3) + P x y * h x y ^ 4 := fun y => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hrow, hh, aj]
  ring

lemma pathS_abs_le (h : X → X → ℝ) (B : ℝ) (hB : ∀ x y, |h x y| ≤ B) (n : ℕ)
    (xs : Fin (n + 1) → X) : |pathS h n xs| ≤ n * B := by
  unfold pathS
  calc |∑ k : Fin n, h (xs k.castSucc) (xs k.succ)|
      ≤ ∑ k : Fin n, |h (xs k.castSucc) (xs k.succ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, B := Finset.sum_le_sum fun k _ => hB _ _
    _ = n * B := by simp

lemma moment2 (P : Matrix X X ℝ) (ν : X → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (h : X → X → ℝ)
    (hh : ∀ x, ∑ y, P x y * h x y = 0) (B : ℝ) (hB : ∀ x y, |h x y| ≤ B) (n : ℕ) :
    EE P ν n (fun xs => pathS h n xs ^ 2) ≤ n * B ^ 2 := by
  induction n with
  | zero => simp [EE, pathS]
  | succ n ih =>
    rw [EE_succ]
    have e : ∀ xs : Fin (n + 1) → X, ∑ y, P (xs (Fin.last n)) y *
        (pathS h (n + 1) (Fin.snoc xs y : Fin (n + 2) → X)) ^ 2 =
        pathS h n xs ^ 2 + aj P h 2 (xs (Fin.last n)) := fun xs => by
      simp only [pathS_snoc]
      exact inner2 P hrow h hh _ _
    have : ∑ xs : Fin (n + 1) → X, wt P ν n xs * ∑ y, P (xs (Fin.last n)) y *
        (pathS h (n + 1) (Fin.snoc xs y : Fin (n + 2) → X)) ^ 2 =
        EE P ν n (fun xs => pathS h n xs ^ 2 + aj P h 2 (xs (Fin.last n))) := by
      unfold EE; exact Finset.sum_congr rfl fun xs _ => by rw [e]
    rw [this]
    have hle : EE P ν n (fun xs => pathS h n xs ^ 2 + aj P h 2 (xs (Fin.last n))) ≤
        EE P ν n (fun xs => pathS h n xs ^ 2 + B ^ 2) :=
      EE_mono P ν hP hν n fun xs => by
        have := aj_abs_le P hP hrow h B hB 2 (xs (Fin.last n))
        linarith [(abs_le.mp this).2]
    have hR : EE P ν n (fun xs => pathS h n xs ^ 2 + B ^ 2) =
        EE P ν n (fun xs => pathS h n xs ^ 2) + B ^ 2 := by
      rw [EE_add, EE_const P ν hrow hν1]
    rw [hR] at hle
    push_cast
    nlinarith [hle, ih]

lemma moment4 (P : Matrix X X ℝ) (ν : X → ℝ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) (h : X → X → ℝ)
    (hh : ∀ x, ∑ y, P x y * h x y = 0) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x y, |h x y| ≤ B) (n : ℕ) :
    EE P ν n (fun xs => pathS h n xs ^ 4) ≤ 10 * B ^ 4 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp [EE, pathS]
  | succ n ih =>
    rw [EE_succ]
    have e : ∀ xs : Fin (n + 1) → X, ∑ y, P (xs (Fin.last n)) y *
        (pathS h (n + 1) (Fin.snoc xs y : Fin (n + 2) → X)) ^ 4 =
        pathS h n xs ^ 4 + 6 * pathS h n xs ^ 2 * aj P h 2 (xs (Fin.last n))
          + 4 * pathS h n xs * aj P h 3 (xs (Fin.last n)) + aj P h 4 (xs (Fin.last n)) :=
      fun xs => by
        simp only [pathS_snoc]
        exact inner4 P hrow h hh _ _
    have : ∑ xs : Fin (n + 1) → X, wt P ν n xs * ∑ y, P (xs (Fin.last n)) y *
        (pathS h (n + 1) (Fin.snoc xs y : Fin (n + 2) → X)) ^ 4 =
        EE P ν n (fun xs => pathS h n xs ^ 4 + 6 * pathS h n xs ^ 2 * aj P h 2 (xs (Fin.last n))
          + 4 * pathS h n xs * aj P h 3 (xs (Fin.last n)) + aj P h 4 (xs (Fin.last n))) := by
      unfold EE; exact Finset.sum_congr rfl fun xs _ => by rw [e]
    rw [this]
    have hle : EE P ν n (fun xs => pathS h n xs ^ 4 + 6 * pathS h n xs ^ 2 * aj P h 2 (xs (Fin.last n))
          + 4 * pathS h n xs * aj P h 3 (xs (Fin.last n)) + aj P h 4 (xs (Fin.last n))) ≤
        EE P ν n (fun xs => (pathS h n xs ^ 4 + (6 * B ^ 2) * pathS h n xs ^ 2)
          + (4 * n * B ^ 4 + B ^ 4)) := by
      refine EE_mono P ν hP hν n fun xs => ?_
      have a2 := (abs_le.mp (aj_abs_le P hP hrow h B hB 2 (xs (Fin.last n)))).2
      have a4 := (abs_le.mp (aj_abs_le P hP hrow h B hB 4 (xs (Fin.last n)))).2
      have a3 := aj_abs_le P hP hrow h B hB 3 (xs (Fin.last n))
      have hs := pathS_abs_le h B hB n xs
      have hm : |pathS h n xs * aj P h 3 (xs (Fin.last n))| ≤ n * B * B ^ 3 := by
        rw [abs_mul]
        exact mul_le_mul hs a3 (abs_nonneg _) (by positivity)
      have hm' := (abs_le.mp hm).2
      have hsq : 0 ≤ pathS h n xs ^ 2 := sq_nonneg _
      have h6 : 6 * pathS h n xs ^ 2 * aj P h 2 (xs (Fin.last n)) ≤ 6 * B ^ 2 * pathS h n xs ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left a2 hsq]
      nlinarith [h6, hm', a4]
    have hR : EE P ν n (fun xs => (pathS h n xs ^ 4 + (6 * B ^ 2) * pathS h n xs ^ 2)
          + (4 * n * B ^ 4 + B ^ 4)) = EE P ν n (fun xs => pathS h n xs ^ 4)
          + (6 * B ^ 2) * EE P ν n (fun xs => pathS h n xs ^ 2) + (4 * n * B ^ 4 + B ^ 4) := by
      rw [EE_add, EE_add, EE_smul, EE_const P ν hrow hν1]
    rw [hR] at hle
    have h2 := moment2 P ν hP hrow hν hν1 h hh B hB n
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hB4 : 0 ≤ B ^ 4 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith [hle, ih, mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 6 * B ^ 2),
      mul_nonneg hn hB4]

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

lemma cyl_meas (Z : ℕ → Ω → X) (hmeas : ∀ (n : ℕ) (x : X), MeasurableSet {ω | Z n ω = x})
    (n : ℕ) (xs : Fin (n + 1) → X) : MeasurableSet {ω | ∀ i : Fin (n + 1), Z i ω = xs i} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => hmeas _ _

lemma measurable_path (Z : ℕ → Ω → X) (hmeas : ∀ (n : ℕ) (x : X), MeasurableSet {ω | Z n ω = x})
    (n : ℕ) {β : Type*} [MeasurableSpace β] (G : (Fin (n + 1) → X) → β) :
    Measurable (fun ω => G (fun i : Fin (n + 1) => Z i ω)) := by
  letI : MeasurableSpace (Fin (n + 1) → X) := ⊤
  have hW : Measurable (fun ω => (fun i : Fin (n + 1) => Z i ω)) := by
    refine measurable_to_countable' fun xs => ?_
    have : (fun ω => (fun i : Fin (n + 1) => Z i ω)) ⁻¹' {xs} =
        {ω | ∀ i : Fin (n + 1), Z i ω = xs i} := by
      ext ω; simp [funext_iff]
    rw [this]; exact cyl_meas Z hmeas n xs
  exact (measurable_from_top (f := G)).comp hW

lemma lintegral_path (μ : Measure Ω) (Z : ℕ → Ω → X)
    (hmeas : ∀ (n : ℕ) (x : X), MeasurableSet {ω | Z n ω = x})
    (n : ℕ) (G : (Fin (n + 1) → X) → ENNReal) :
    ∫⁻ ω, G (fun i : Fin (n + 1) => Z i ω) ∂μ =
      ∑ xs : Fin (n + 1) → X, G xs * μ {ω | ∀ i : Fin (n + 1), Z i ω = xs i} := by
  have key : ∀ ω, G (fun i : Fin (n + 1) => Z i ω) =
      ∑ xs : Fin (n + 1) → X,
        ({ω | ∀ i : Fin (n + 1), Z i ω = xs i}).indicator (fun _ => G xs) ω := by
    intro ω
    rw [Finset.sum_eq_single (fun i : Fin (n + 1) => Z i ω)]
    · simp [Set.indicator]
    · intro xs _ hne
      have : ω ∉ {ω | ∀ i : Fin (n + 1), Z i ω = xs i} := by
        intro hω
        apply hne
        funext i
        exact (hω i).symm
      simp [Set.indicator_of_notMem this]
    · simp
  simp_rw [key]
  rw [lintegral_finset_sum]
  · refine Finset.sum_congr rfl fun xs _ => ?_
    rw [lintegral_indicator_const (cyl_meas Z hmeas n xs)]
  · intro xs _
    exact measurable_const.indicator (cyl_meas Z hmeas n xs)

end Meas

lemma pathS_eq_range {Ω : Type*} (Z : ℕ → Ω → X) (h : X → X → ℝ) (t : ℕ) (ω : Ω) :
    pathS h t (fun i : Fin (t + 1) => Z i ω) = ∑ k ∈ Finset.range t, h (Z k ω) (Z (k + 1) ω) := by
  unfold pathS
  have := Fin.sum_univ_eq_sum_range (fun k => h (Z k ω) (Z (k + 1) ω)) t
  rw [← this]
  simp

theorem markov_mds_slln {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (Z : ℕ → Ω → X) (hmeas : ∀ (n : ℕ) (x : X), MeasurableSet {ω | Z n ω = x})
    (hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → X),
      μ {ω | ∀ i : Fin (n + 1), Z i ω = xs i} =
        ENNReal.ofReal (ν (xs 0) * ∏ i : Fin n, P (xs i.castSucc) (xs i.succ)))
    (h : X → X → ℝ) (hh : ∀ x, ∑ y, P x y * h x y = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => (1 / (t : ℝ)) * ∑ k ∈ Finset.range t, h (Z k ω) (Z (k + 1) ω))
      atTop (𝓝 0) := by
  set B : ℝ := ∑ x, ∑ y, |h x y| with hBdef
  have hB : ∀ x y, |h x y| ≤ B := fun x y =>
    (Finset.single_le_sum (f := fun y => |h x y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, |h x y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let f : ℕ → Ω → ENNReal := fun t ω =>
    ENNReal.ofReal ((pathS h t (fun i : Fin (t + 1) => Z i ω) / t) ^ 4)
  have hfm : ∀ t, Measurable (f t) := fun t =>
    measurable_path Z hmeas t (fun xs => ENNReal.ofReal ((pathS h t xs / t) ^ 4))
  have hint : ∀ t, ∫⁻ ω, f t ω ∂μ ≤ ENNReal.ofReal (10 * B ^ 4 / (t : ℝ) ^ 2) := by
    intro t
    have := lintegral_path μ Z hmeas t (fun xs => ENNReal.ofReal ((pathS h t xs / t) ^ 4))
    show ∫⁻ ω, ENNReal.ofReal ((pathS h t (fun i : Fin (t + 1) => Z i ω) / t) ^ 4) ∂μ ≤ _
    rw [this]
    simp_rw [hlaw]
    have hw : ∀ xs : Fin (t + 1) → X, ν (xs 0) * ∏ i : Fin t, P (xs i.castSucc) (xs i.succ)
        = wt P ν t xs := fun _ => rfl
    simp_rw [hw]
    calc ∑ xs : Fin (t + 1) → X, ENNReal.ofReal ((pathS h t xs / t) ^ 4) *
          ENNReal.ofReal (wt P ν t xs)
        = ∑ xs : Fin (t + 1) → X, ENNReal.ofReal ((pathS h t xs / t) ^ 4 * wt P ν t xs) :=
          Finset.sum_congr rfl fun xs _ => (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (∑ xs : Fin (t + 1) → X, (pathS h t xs / t) ^ 4 * wt P ν t xs) :=
          (ENNReal.ofReal_sum_of_nonneg fun xs _ =>
            mul_nonneg (by positivity) (wt_nonneg P ν hP hν t xs)).symm
      _ ≤ ENNReal.ofReal (10 * B ^ 4 / (t : ℝ) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have e1 : ∑ xs : Fin (t + 1) → X, (pathS h t xs / t) ^ 4 * wt P ν t xs =
              EE P ν t (fun xs => (1 / (t : ℝ) ^ 4) * pathS h t xs ^ 4) := by
            unfold EE
            refine Finset.sum_congr rfl fun xs _ => ?_
            rw [div_pow]; ring
          rw [e1, EE_smul]
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · simp
          · have m4 := moment4 P ν hP hrow hν hν1 h hh B hB0 hB t
            have htpos : (0 : ℝ) < t := by exact_mod_cast ht
            calc 1 / (t : ℝ) ^ 4 * EE P ν t (fun xs => pathS h t xs ^ 4)
                ≤ 1 / (t : ℝ) ^ 4 * (10 * B ^ 4 * (t : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left m4 (by positivity)
              _ = 10 * B ^ 4 / (t : ℝ) ^ 2 := by field_simp
  have hsumm : Summable (fun t : ℕ => 10 * B ^ 4 / (t : ℝ) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (10 * B ^ 4)).congr
      fun t => by rw [mul_one_div]
  have hsum : ∑' t, ∫⁻ ω, f t ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' t : ℕ, ENNReal.ofReal (10 * B ^ 4 / (t : ℝ) ^ 2)) ?_
      (ENNReal.tsum_le_tsum hint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hlt : ∀ᵐ ω ∂μ, ∑' t, f t ω < ⊤ := by
    have hm : Measurable (fun ω => ∑' t, f t ω) := Measurable.ennreal_tsum hfm
    have hl : ∫⁻ ω, ∑' t, f t ω ∂μ ≠ ⊤ := by
      rw [lintegral_tsum (fun t => (hfm t).aemeasurable)]; exact hsum
    exact ae_lt_top hm hl
  filter_upwards [hlt] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun t : ℕ => (pathS h t (fun i : Fin (t + 1) => Z i ω) / t) ^ 4)
      atTop (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    rw [ENNReal.toReal_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp, f]
    exact ENNReal.toReal_ofReal (by positivity)
  have h3 : Tendsto (fun t : ℕ => pathS h t (fun i : Fin (t + 1) => Z i ω) / t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 (ε ^ 4) (by positivity)
    refine ⟨N, fun t ht => ?_⟩
    have h4 := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h4
    rw [Real.dist_eq, sub_zero]
    by_contra hcon
    push_neg at hcon
    have h5 : ε ^ 4 ≤ |pathS h t (fun i : Fin (t + 1) => Z i ω) / t| ^ 4 :=
      pow_le_pow_left₀ hε.le hcon 4
    rw [Even.pow_abs (by decide)] at h5
    linarith
  refine h3.congr fun t => ?_
  rw [pathS_eq_range]
  ring

end M1

end

section

set_option autoImplicit false

open Matrix Finset

namespace M1

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma pow_entry_nonneg (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (x y : X) :
    0 ≤ (P ^ n) x y := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP _ _) (ih _ _)

lemma vecMul_pow_eq (P : Matrix X X ℝ) (π : X → ℝ) (h : Matrix.vecMul π P = π) (n : ℕ) :
    Matrix.vecMul π (P ^ n) = π := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]

theorem exists_stationary_of_stochastic [Nonempty X]
    (P : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1) :
    ∃ π : X → ℝ, (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ Matrix.vecMul π P = π := by

  have hdet : (Pᵀ - 1 : Matrix X X ℝ).det = 0 := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_transpose,
      Matrix.transpose_one]
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => ?_, ?_⟩
    · have := congrFun h x₀; simp at this
    · ext x
      simp [Matrix.sub_mulVec, Matrix.mulVec, dotProduct, hrow x, Matrix.one_apply]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hvP : Matrix.vecMul v P = v := by
    have : Pᵀ *ᵥ v = v := by
      have := hv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
      exact this
    rw [← Matrix.mulVec_transpose]; exact this
  set u : X → ℝ := fun x => |v x| with hu
  have hge : ∀ y, u y ≤ Matrix.vecMul u P y := by
    intro y
    have h1 : v y = ∑ x, v x * P x y := by
      have := congrFun hvP y
      rw [Matrix.vecMul, dotProduct] at this
      exact this.symm
    calc u y = |∑ x, v x * P x y| := by rw [hu]; simp only; rw [← h1]
      _ ≤ ∑ x, |v x * P x y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, u x * P x y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hnn x y)]
      _ = Matrix.vecMul u P y := by rw [Matrix.vecMul, dotProduct]
  have hsum_eq : ∑ y, Matrix.vecMul u P y = ∑ x, u x := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, hrow, mul_one]
  have heq : ∀ y, Matrix.vecMul u P y = u y := by
    have h0 : ∑ y, (Matrix.vecMul u P y - u y) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (hge y))).mp h0
    intro y
    have := this y (Finset.mem_univ y)
    linarith
  have hupos : 0 < ∑ x, u x := by
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact hv0 (funext hcon)
    refine lt_of_lt_of_le (abs_pos.mpr hx) ?_
    exact Finset.single_le_sum (f := u) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  set s : ℝ := ∑ x, u x with hs_def
  refine ⟨fun x => u x / s, fun x => div_nonneg (abs_nonneg _) hupos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, ← hs_def, div_self hupos.ne']
  · ext y
    simp only [Matrix.vecMul, dotProduct] at heq ⊢
    rw [show (∑ x, u x / s * P x y) = (∑ x, u x * P x y) / s by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring]
    rw [heq y]

theorem stationary_pos_of_irreducible
    (P : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ P x y)
    (hirr : ∀ x y : X, ∃ n : ℕ, 0 < (P ^ n) x y) (π : X → ℝ) (hπnn : ∀ x, 0 ≤ π x)
    (hπsum : ∑ x, π x = 1) (hπP : Matrix.vecMul π P = π) : ∀ x, 0 < π x := by
  intro x
  by_contra hcon
  have hx : π x = 0 := le_antisymm (not_lt.mp hcon) (hπnn x)
  have hall : ∀ y, π y = 0 := by
    intro y
    obtain ⟨n, hn⟩ := hirr y x
    have h1 := congrFun (vecMul_pow_eq P π hπP n) x
    rw [Matrix.vecMul, dotProduct, hx] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (hπnn z) (pow_entry_nonneg P hnn n z x))).mp h1 y (Finset.mem_univ y)
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h hn.ne'
  have : ∑ x, π x = 0 := Finset.sum_eq_zero fun y _ => hall y
  linarith

end M1

end

section

set_option autoImplicit false

open Matrix Finset Module

namespace M1P

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma pent_nonneg (P : Matrix X X ℝ) (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (x y : X) :
    0 ≤ (P ^ n) x y := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hP _ _) (ih _ _)

lemma harmonic_const [Nonempty X] (P : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) (hirr : ∀ x y : X, ∃ n : ℕ, 0 < (P ^ n) x y)
    (g : X → ℝ) (hg : P *ᵥ g = g) (x y : X) : g x = g y := by
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hmax : ∀ z, g z ≤ g x₀ := fun z => hx₀ z (Finset.mem_univ z)

  have step : ∀ a, g a = g x₀ → ∀ b, 0 < P a b → g b = g x₀ := by
    intro a ha b hb
    have h1 : ∑ z, P a z * g z = g a := by
      have := congrFun hg a
      simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ z, P a z * (g x₀ - g z) = 0 := by
      have : ∑ z, P a z * (g x₀ - g z) = g x₀ * ∑ z, P a z - ∑ z, P a z * g z := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [this, hrow, h1, ha]; ring
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (hnn a z) (sub_nonneg.mpr (hmax z)))).mp h2 b (Finset.mem_univ b)
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hb.ne'
    · linarith
  have reach : ∀ n a b, g a = g x₀ → 0 < (P ^ n) a b → g b = g x₀ := by
    intro n
    induction n with
    | zero =>
      intro a b ha h
      have : a = b := by
        by_contra hne
        simp [Matrix.one_apply, hne] at h
      subst this; exact ha
    | succ n ih =>
      intro a b ha h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨z, _, hz⟩ := Finset.exists_lt_of_sum_lt
        (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := fun z => P a z * (P ^ n) z b) (by simpa using h)
      have hz' : 0 < P a z * (P ^ n) z b := hz
      have hPaz : 0 < P a z := by
        by_contra hc
        have : P a z * (P ^ n) z b ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (pent_nonneg P hnn n z b)
        linarith
      have hPzb : 0 < (P ^ n) z b := by
        by_contra hc
        have : P a z * (P ^ n) z b ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hnn a z) (not_lt.mp hc)
        linarith
      exact ih z b (step a ha z hPaz) hPzb
  have hall : ∀ b, g b = g x₀ := by
    intro b
    obtain ⟨n, hn⟩ := hirr x₀ b
    exact reach n x₀ b rfl hn
  rw [hall x, hall y]

theorem poisson_solvable [Nonempty X] (P : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ P x y)
    (hrow : ∀ x, ∑ y, P x y = 1) (hirr : ∀ x y : X, ∃ n : ℕ, 0 < (P ^ n) x y)
    (π : X → ℝ) (hπsum : ∑ x, π x = 1) (hπP : Matrix.vecMul π P = π)
    (f : X → ℝ) (hf : ∑ x, π x * f x = 0) :
    ∃ g : X → ℝ, ∀ x, g x - (P *ᵥ g) x = f x := by
  let T : (X → ℝ) →ₗ[ℝ] (X → ℝ) := Matrix.mulVecLin (1 - P)
  let ell : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ x, π x * g x
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring }
  have hcard : finrank ℝ (X → ℝ) = Fintype.card X := Module.finrank_fintype_fun_eq_card ℝ

  have hkerT : LinearMap.ker T = ℝ ∙ (fun _ : X => (1 : ℝ)) := by
    ext g
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hg
      have hg' : P *ᵥ g = g := by
        have : (1 - P) *ᵥ g = 0 := hg
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
        exact this.symm
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      refine ⟨g x₀, ?_⟩
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact harmonic_const P hnn hrow hirr g hg' x₀ y
    · rintro ⟨c, rfl⟩
      show (1 - P) *ᵥ (c • fun _ : X => (1 : ℝ)) = 0
      have hP1 : P *ᵥ (fun _ : X => (1 : ℝ)) = fun _ => 1 := by
        ext x; simp [Matrix.mulVec, dotProduct, hrow x]
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, hP1, sub_self, smul_zero]
  have hfinT : finrank ℝ (LinearMap.ker T) = 1 := by
    rw [hkerT]; exact finrank_span_singleton (fun h => by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
      have := congrFun h x₀; simp at this)
  have hrankT := LinearMap.finrank_range_add_finrank_ker T

  have hrange_ell : LinearMap.range ell = ⊤ := by
    have : ∃ x, π x ≠ 0 := by
      by_contra hc; push_neg at hc
      have : ∑ x, π x = 0 := Finset.sum_eq_zero fun x _ => hc x
      linarith
    obtain ⟨x, hx⟩ := this
    rw [eq_top_iff]
    intro c _
    refine ⟨fun y => if y = x then c / π x else 0, ?_⟩
    show ∑ y, π y * (if y = x then c / π x else 0) = c
    simp [hx] <;> field_simp
  have hrank_ell := LinearMap.finrank_range_add_finrank_ker ell
  rw [hrange_ell, finrank_top, finrank_self] at hrank_ell
  have hle : LinearMap.range T ≤ LinearMap.ker ell := by
    rintro _ ⟨g, rfl⟩
    show ∑ x, π x * ((1 - P) *ᵥ g) x = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have : ∑ x, π x * (P *ᵥ g) x = ∑ x, π x * g x := by
      have h1 : Matrix.vecMul π P ⬝ᵥ g = π ⬝ᵥ (P *ᵥ g) := (Matrix.dotProduct_mulVec π P g).symm
      rw [hπP] at h1
      simpa [dotProduct] using h1.symm
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, this, sub_self]
  have heq : LinearMap.range T = LinearMap.ker ell :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hfmem : f ∈ LinearMap.ker ell := by
    rw [LinearMap.mem_ker]; exact hf
  rw [← heq] at hfmem
  obtain ⟨g, hg⟩ := hfmem
  refine ⟨g, fun x => ?_⟩
  have := congrFun hg x
  have e : (1 - P) *ᵥ g = fun x => g x - (P *ᵥ g) x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  simp only [T, Matrix.mulVecLin_apply, e] at this
  exact this

end M1P

end

section

set_option autoImplicit false

open MeasureTheory Filter Topology Finset Matrix

namespace M1F

variable {X : Type*} [Fintype X] [DecidableEq X]

def vc (z : ℕ → X) (x : X) (t : ℕ) : ℕ := ((Finset.range t).filter (fun k => z k = x)).card

def pc (z : ℕ → X) (x y : X) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun k => z k = x ∧ z (k + 1) = y)).card

theorem visit_freq [Nonempty X] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hirr : ∀ x y : X, ∃ n : ℕ, 0 < (P ^ n) x y)
    (π : X → ℝ) (hπsum : ∑ x, π x = 1) (hπP : Matrix.vecMul π P = π)
    (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (Z : ℕ → Ω → X) (hmeas : ∀ (n : ℕ) (x : X), MeasurableSet {ω | Z n ω = x})
    (hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → X),
      μ {ω | ∀ i : Fin (n + 1), Z i ω = xs i} =
        ENNReal.ofReal (ν (xs 0) * ∏ i : Fin n, P (xs i.castSucc) (xs i.succ))) :
    ∀ᵐ ω ∂μ, ∀ x : X,
      Tendsto (fun t : ℕ => (vc (fun k => Z k ω) x t : ℝ) / t) atTop (𝓝 (π x)) := by
  rw [ae_all_iff]
  intro x
  set f : X → ℝ := fun z => (if z = x then 1 else 0) - π x with hfdef
  have hf : ∑ z, π z * f z = 0 := by
    simp only [hfdef, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, hπsum]
    ring
  obtain ⟨g, hg⟩ := M1P.poisson_solvable P hnn hrow hirr π hπsum hπP f hf
  set h : X → X → ℝ := fun u v => g v - (P *ᵥ g) u with hh_def
  have hh : ∀ u, ∑ y, P u y * h u y = 0 := by
    intro u
    simp only [hh_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
    simp only [Matrix.mulVec, dotProduct]
    ring
  have M := M1.markov_mds_slln μ P hnn hrow ν hν hν1 Z hmeas hlaw h hh
  filter_upwards [M] with ω hω
  set G : ℝ := ∑ y, |g y| with hG
  have hgb : ∀ z, |g z| ≤ G := fun z =>
    Finset.single_le_sum (f := fun y => |g y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
  have hsum : ∀ t : ℕ, ∑ k ∈ Finset.range t, f (Z k ω) =
      ∑ k ∈ Finset.range t, h (Z k ω) (Z (k + 1) ω) + (g (Z 0 ω) - g (Z t ω)) := by
    intro t
    have e : ∀ k, f (Z k ω) = h (Z k ω) (Z (k + 1) ω) + (g (Z k ω) - g (Z (k + 1) ω)) := by
      intro k
      have := hg (Z k ω)
      simp only [hh_def]
      linarith
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k => g (Z k ω)) t]
  have hcount : ∀ t : ℕ, ∑ k ∈ Finset.range t, f (Z k ω) =
      (vc (fun k => Z k ω) x t : ℝ) - t * π x := by
    intro t
    simp only [hfdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      vc, Finset.sum_boole]
  have hrem : Tendsto (fun t : ℕ => (g (Z 0 ω) - g (Z t ω)) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) (tendsto_const_div_atTop_nhds_zero_nat (2 * G))
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg t)
    calc |g (Z 0 ω) - g (Z t ω)| ≤ |g (Z 0 ω)| + |g (Z t ω)| := abs_sub _ _
      _ ≤ 2 * G := by linarith [hgb (Z 0 ω), hgb (Z t ω)]
  have hcomb : Tendsto (fun t : ℕ => (1 / (t : ℝ)) *
      ∑ k ∈ Finset.range t, h (Z k ω) (Z (k + 1) ω) + (g (Z 0 ω) - g (Z t ω)) / t)
      atTop (𝓝 0) := by simpa using hω.add hrem
  have hfin : Tendsto (fun t : ℕ => (vc (fun k => Z k ω) x t : ℝ) / t - π x) atTop (𝓝 0) := by
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have := hsum t
    rw [hcount t] at this
    field_simp
    linarith
  simpa using hfin.add_const (π x)

theorem pair_freq [Nonempty X] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hirr : ∀ x y : X, ∃ n : ℕ, 0 < (P ^ n) x y)
    (π : X → ℝ) (hπsum : ∑ x, π x = 1) (hπP : Matrix.vecMul π P = π)
    (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (Z : ℕ → Ω → X) (hmeas : ∀ (n : ℕ) (x : X), MeasurableSet {ω | Z n ω = x})
    (hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → X),
      μ {ω | ∀ i : Fin (n + 1), Z i ω = xs i} =
        ENNReal.ofReal (ν (xs 0) * ∏ i : Fin n, P (xs i.castSucc) (xs i.succ))) :
    ∀ᵐ ω ∂μ, ∀ x y : X,
      Tendsto (fun t : ℕ => (pc (fun k => Z k ω) x y t : ℝ) / t) atTop (𝓝 (π x * P x y)) := by
  have hV := visit_freq μ P hnn hrow hirr π hπsum hπP ν hν hν1 Z hmeas hlaw
  have hall : ∀ x y : X, ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℕ => (pc (fun k => Z k ω) x y t : ℝ) / t) atTop (𝓝 (π x * P x y)) := by
    intro x y
    set h : X → X → ℝ := fun u v =>
      (if u = x ∧ v = y then 1 else 0) - (if u = x then P x y else 0) with hh_def
    have hh : ∀ u, ∑ w, P u w * h u w = 0 := by
      intro u
      simp only [hh_def, mul_sub, Finset.sum_sub_distrib]
      by_cases hu : u = x
      · subst hu
        simp only [if_true, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ]
        rw [← Finset.sum_mul, hrow]
        ring
      · simp [hu]
    have M := M1.markov_mds_slln μ P hnn hrow ν hν hν1 Z hmeas hlaw h hh
    filter_upwards [M, hV] with ω hω hVω
    have hid : ∀ t : ℕ, ∑ k ∈ Finset.range t, h (Z k ω) (Z (k + 1) ω) =
        (pc (fun k => Z k ω) x y t : ℝ) - P x y * (vc (fun k => Z k ω) x t : ℝ) := by
      intro t
      simp only [hh_def, Finset.sum_sub_distrib, Finset.sum_boole, pc, vc]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    have hfin : Tendsto (fun t : ℕ => (1 / (t : ℝ)) *
        ∑ k ∈ Finset.range t, h (Z k ω) (Z (k + 1) ω) + P x y * ((vc (fun k => Z k ω) x t : ℝ) / t))
        atTop (𝓝 (π x * P x y)) := by
      have := hω.add ((hVω x).const_mul (P x y))
      simpa [mul_comm] using this
    refine hfin.congr fun t => ?_
    rw [hid t]
    ring
  exact ae_all_iff.mpr fun x => ae_all_iff.mpr (hall x)

end M1F

end
end ProcessingNetworks.MArP.E7.F1

open MeasureTheory ProbabilityTheory Filter Topology

namespace ProcessingNetworks.MArP.E7

namespace F1

theorem pmf_sum_toReal {S : Type*} [Fintype S] (p : PMF S) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top p y), h]
  simp

theorem stepIter_toReal {S : Type*} [Fintype S] [DecidableEq S] (G : S → PMF S) (n : ℕ) (x y : S) :
    (ProcessingNetworks.Stability.stepIter G n x y).toReal =
      ((Matrix.of fun a b => (G a b).toReal) ^ n) x y := by
  induction n generalizing x with
  | zero =>
    simp only [ProcessingNetworks.Stability.stepIter, PMF.pure_apply, pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    simp only [ProcessingNetworks.Stability.stepIter, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)), pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ENNReal.toReal_mul, ih]
    rfl

end F1

theorem dtmc_cyl {S Ω : Type*} [MeasurableSpace S] [MeasureSpace Ω]
    (G : S → PMF S) (ρ : PMF S) (Y : ℕ → Ω → S) (hY : IsDTMC G ρ Y) :
    ∀ (n : ℕ) (xs : Fin (n + 1) → S),
      ℙ {ω | ∀ i : Fin (n + 1), Y i ω = xs i} =
        ENNReal.ofReal ((ρ (xs 0)).toReal *
          ∏ i : Fin n, (G (xs i.castSucc) (xs i.succ)).toReal) := by
  intro n
  induction n with
  | zero =>
    intro xs
    have hset : {ω | ∀ i : Fin (0 + 1), Y i ω = xs i} = {ω | Y 0 ω = xs 0} := by
      ext ω; simp [Fin.forall_fin_one]
    rw [hset, hY.initial]
    simp [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  | succ n ih =>
    intro xs
    have hset : {ω | ∀ i : Fin (n + 1 + 1), Y i ω = xs i} =
        {ω | (∀ k : Fin (n + 1), Y k ω = (fun k : Fin (n + 1) => xs k.castSucc) k) ∧
          Y (n + 1) ω = xs (Fin.last (n + 1))} := by
      ext ω
      simp only [Set.mem_setOf_eq, Fin.forall_fin_succ' (P := fun i => Y i ω = xs i),
        Fin.val_castSucc, Fin.val_last]
    rw [hset, hY.markov n (fun k : Fin (n + 1) => xs k.castSucc) (xs (Fin.last (n + 1))),
      ih (fun k : Fin (n + 1) => xs k.castSucc), Fin.prod_univ_castSucc, ← mul_assoc]
    conv_rhs => rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    rfl

theorem jumpMatrix_toReal {S : Type*} [DecidableEq S] {Λ : S → S → ℝ} (hΛ : IsGenerator Λ) (x y : S) :
    (jumpMatrix hΛ x y).toReal = if y = x then 0 else Λ x y / exitRate Λ x := by
  have hpos : 0 < exitRate Λ x := hΛ.exit_pos x
  change (ENNReal.ofReal (@ite ℝ (y = x) (Classical.propDecidable (y = x)) 0
    (Λ x y / exitRate Λ x))).toReal = _
  by_cases h : y = x
  · rw [if_pos h, if_pos h]; simp
  · have hnn : 0 ≤ Λ x y / exitRate Λ x :=
      div_nonneg (hΛ.offDiag_nonneg x y (Ne.symm h)) hpos.le
    rw [if_neg h, if_neg h, ENNReal.toReal_ofReal hnn]

theorem jump_freq {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (G : S → PMF S) (hirr : ProcessingNetworks.Stability.Irreducible G)
    (ν : S → ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (hνG : ∀ y, ∑ x, ν x * (G x y).toReal = ν y)
    (ρ : PMF S) (Y : ℕ → Ω → S) (hY : IsDTMC G ρ Y) :
    ∀ᵐ ω, (∀ x, Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, if Y k ω = x then (1 : ℝ) else 0) atTop (𝓝 (ν x))) ∧
      (∀ x y, Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N, if Y k ω = x ∧ Y (k + 1) ω = y then (1 : ℝ) else 0) atTop
          (𝓝 (ν x * (G x y).toReal))) := by
  have hne : Nonempty S := ⟨ρ.support_nonempty.some⟩
  set P : Matrix S S ℝ := Matrix.of fun a b => (G a b).toReal with hPdef
  have hnn : ∀ x y, 0 ≤ P x y := fun x y => ENNReal.toReal_nonneg
  have hrow : ∀ x, ∑ y, P x y = 1 := fun x => F1.pmf_sum_toReal (G x)
  have hirrP : ∀ x y : S, ∃ n : ℕ, 0 < (P ^ n) x y := by
    intro x y
    obtain ⟨n, hn⟩ := hirr x y
    refine ⟨n, ?_⟩
    rw [hPdef, ← F1.stepIter_toReal]
    exact ENNReal.toReal_pos hn.ne' (PMF.apply_ne_top _ _)
  have hνP : Matrix.vecMul ν P = ν := by
    funext y
    simp only [Matrix.vecMul, dotProduct, hPdef, Matrix.of_apply]
    exact hνG y
  have hρ0 : ∀ x, 0 ≤ (ρ x).toReal := fun x => ENNReal.toReal_nonneg
  have hρ1 : ∑ x, (ρ x).toReal = 1 := F1.pmf_sum_toReal ρ
  have hmeas : ∀ (n : ℕ) (x : S), MeasurableSet {ω | Y n ω = x} :=
    fun n x => hY.measurable n (measurableSet_singleton x)
  have hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → S),
      (ℙ : Measure Ω) {ω | ∀ i : Fin (n + 1), Y i ω = xs i} =
        ENNReal.ofReal ((fun x => (ρ x).toReal) (xs 0) *
          ∏ i : Fin n, P (xs i.castSucc) (xs i.succ)) := by
    intro n xs
    rw [dtmc_cyl G ρ Y hY n xs]
    rfl
  have hV := F1.M1F.visit_freq (ℙ : Measure Ω) P hnn hrow hirrP ν hν1 hνP
    (fun x => (ρ x).toReal) hρ0 hρ1 Y hmeas hlaw
  have hPr := F1.M1F.pair_freq (ℙ : Measure Ω) P hnn hrow hirrP ν hν1 hνP
    (fun x => (ρ x).toReal) hρ0 hρ1 Y hmeas hlaw
  filter_upwards [hV, hPr] with ω h1 h2
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · refine (h1 x).congr fun N => ?_
    rw [Finset.sum_boole, one_div_mul_eq_div]
    rfl
  · refine (h2 x y).congr fun N => ?_
    rw [Finset.sum_boole, one_div_mul_eq_div]
    rfl

theorem ctmc_stationary_exists {S : Type*} [Fintype S] [Nonempty S] {Λ : S → S → ℝ}
    (hΛ : IsGenerator Λ) :
    ∃ π : PMF S, ProcessingNetworks.Stability.IsStationaryDistribution
      (jumpMatrix hΛ) (exitRate Λ) π := by
  classical
  set P : Matrix S S ℝ := Matrix.of fun a b => (jumpMatrix hΛ a b).toReal with hPdef
  have hnn : ∀ x y, 0 ≤ P x y := fun x y => ENNReal.toReal_nonneg
  have hrow : ∀ x, ∑ y, P x y = 1 := fun x => F1.pmf_sum_toReal (jumpMatrix hΛ x)
  obtain ⟨ν, hν0, hν1, hνP⟩ := F1.M1.exists_stationary_of_stochastic P hnn hrow
  have hlam : ∀ x, 0 < exitRate Λ x := fun x => hΛ.exit_pos x
  set w : S → ℝ := fun x => ν x / exitRate Λ x with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => div_nonneg (hν0 x) (hlam x).le
  have hex : ∃ x, 0 < ν x := by
    by_contra hcon
    push Not at hcon
    have : ∑ x, ν x ≤ 0 := Finset.sum_nonpos fun x _ => hcon x
    linarith
  obtain ⟨x0, hx0⟩ := hex
  set c : ℝ := ∑ x, w x with hc
  have hcpos : 0 < c :=
    Finset.sum_pos' (fun x _ => hw0 x) ⟨x0, Finset.mem_univ _, div_pos hx0 (hlam x0)⟩
  have hsum : ∑ x, ENNReal.ofReal (w x / c) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (hw0 x) hcpos.le),
      ← Finset.sum_div, ← hc, div_self hcpos.ne', ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype (fun x => ENNReal.ofReal (w x / c)) hsum, fun y => ?_⟩
  simp only [PMF.ofFintype_apply, tsum_fintype]
  have hterm : ∀ x, ENNReal.ofReal (w x / c) * ENNReal.ofReal (exitRate Λ x) * jumpMatrix hΛ x y =
      ENNReal.ofReal (ν x * P x y / c) := by
    intro x
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (jumpMatrix hΛ x) y),
      ← ENNReal.ofReal_mul (div_nonneg (hw0 x) hcpos.le),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (hw0 x) hcpos.le) (hlam x).le)]
    congr 1
    simp only [hw, hPdef, Matrix.of_apply]
    field_simp [(hlam x).ne']
  rw [Finset.sum_congr rfl fun x _ => hterm x,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => div_nonneg (mul_nonneg (hν0 x) (hnn x y)) hcpos.le),
    ← ENNReal.ofReal_mul (div_nonneg (hw0 y) hcpos.le)]
  congr 1
  rw [← Finset.sum_div]
  have hy : ∑ x, ν x * P x y = ν y := by
    have := congrFun hνP y
    simpa [Matrix.vecMul, dotProduct] using this
  rw [hy]
  simp only [hw]
  field_simp [(hlam y).ne']

theorem ctmc_stationary_to_jump {S : Type*} [Fintype S] {Λ : S → S → ℝ}
    (hΛ : IsGenerator Λ) (π : PMF S)
    (hπ : ProcessingNetworks.Stability.IsStationaryDistribution (jumpMatrix hΛ) (exitRate Λ) π) :
    0 < ∑ x, (π x).toReal * exitRate Λ x ∧
    ∀ y, ∑ x, (π x).toReal * exitRate Λ x * (jumpMatrix hΛ x y).toReal =
      (π y).toReal * exitRate Λ y := by
  have hlam : ∀ x, 0 < exitRate Λ x := fun x => hΛ.exit_pos x
  refine ⟨?_, fun y => ?_⟩
  · obtain ⟨x0, hx0⟩ := π.support_nonempty
    refine Finset.sum_pos' (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hlam x).le)
      ⟨x0, Finset.mem_univ _, mul_pos ?_ (hlam x0)⟩
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hx0) (PMF.apply_ne_top _ _)
  · have h := congrArg ENNReal.toReal (hπ y)
    rw [tsum_fintype, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top) (PMF.apply_ne_top _ _))] at h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlam _).le] at h
    exact h

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace ProcessingNetworks.MArP.E7

namespace F2

section
variable {S Ω : Type*} [MeasurableSpace S] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ} {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S}

lemma le_zero_null (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) :
    ℙ {ω | τ n ω ≤ 0} = 0 := by
  have h1 := hX.clock_exp n 0 le_rfl
  simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h1
  have hm : MeasurableSet {ω | 0 < τ n ω} :=
    measurableSet_lt measurable_const (hX.clock_measurable n)
  have hc := prob_compl_eq_one_sub (μ := (ℙ : Measure Ω)) hm
  rw [h1, tsub_self] at hc
  have : {ω | τ n ω ≤ 0} = {ω | 0 < τ n ω}ᶜ := by ext ω; simp [not_lt]
  rw [this, hc]

lemma pos_ae (hX : IsJumpHoldCTMC hΛ ρ Y τ X) : ∀ᵐ ω, ∀ n, 0 < τ n ω := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  simpa [not_lt] using le_zero_null hX n

lemma cdf (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) (a : ℝ) :
    ℙ {ω | τ n ω ≤ a} = if 0 ≤ a then 1 - ENNReal.ofReal (Real.exp (-a)) else 0 := by
  split_ifs with ha
  · have hm : MeasurableSet {ω | a < τ n ω} :=
      measurableSet_lt measurable_const (hX.clock_measurable n)
    have hc := prob_compl_eq_one_sub (μ := (ℙ : Measure Ω)) hm
    rw [hX.clock_exp n a ha] at hc
    have : {ω | τ n ω ≤ a} = {ω | a < τ n ω}ᶜ := by ext ω; simp [not_lt]
    rw [this, hc]
  · refine le_antisymm ?_ bot_le
    calc ℙ {ω | τ n ω ≤ a} ≤ ℙ {ω | τ n ω ≤ 0} :=
          measure_mono fun ω (h : τ n ω ≤ a) => (show τ n ω ≤ 0 by
            push Not at ha; linarith)
      _ = 0 := le_zero_null hX n

lemma ident (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n m : ℕ) :
    IdentDistrib (τ n) (τ m) ℙ ℙ := by
  refine ⟨(hX.clock_measurable n).aemeasurable, (hX.clock_measurable m).aemeasurable, ?_⟩
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (hX.clock_measurable n) measurableSet_Iic,
    Measure.map_apply (hX.clock_measurable m) measurableSet_Iic]
  exact (cdf hX n a).trans (cdf hX m a).symm

lemma lintegral_eq_one (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (τ n ω) = 1 := by
  have hnn : 0 ≤ᵐ[ℙ] τ n := by
    filter_upwards [pos_ae hX] with ω hω using (hω n).le
  rw [lintegral_eq_lintegral_meas_lt _ hnn (hX.clock_measurable n).aemeasurable]
  have : ∫⁻ t in Set.Ioi (0 : ℝ), ℙ {a : Ω | t < τ n a} =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact hX.clock_exp n t (le_of_lt ht)
  rw [this, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  · have h := exp_neg_integrableOn_Ioi 0 (zero_lt_one' ℝ)
    simp only [neg_mul, one_mul] at h
    exact h
  · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le

lemma integrable (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) : Integrable (τ n) ℙ := by
  have hnn : 0 ≤ᵐ[ℙ] τ n := by
    filter_upwards [pos_ae hX] with ω hω using (hω n).le
  refine ⟨(hX.clock_measurable n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_eq_one hX n]
  exact ENNReal.one_lt_top

lemma integral_eq_one (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) : ∫ ω, τ n ω = 1 := by
  have hnn : 0 ≤ᵐ[ℙ] τ n := by
    filter_upwards [pos_ae hX] with ω hω using (hω n).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn (hX.clock_measurable n).aestronglyMeasurable,
    lintegral_eq_one hX n, ENNReal.toReal_one]

lemma slln_sub (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (κ : ℕ → ℕ) (hκ : StrictMono κ) :
    ∀ᵐ ω, Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, τ (κ i) ω) / m) atTop (𝓝 1) := by
  have h := strong_law_ae_real (μ := (ℙ : Measure Ω)) (fun i => τ (κ i))
    ((ident hX (κ 0) 0).integrable_iff.2 (integrable hX 0))
    (fun i j hij => hX.clock_iid.indepFun (hκ.injective.ne hij))
    (fun i => (ident hX (κ i) 0).trans (ident hX (κ 0) 0).symm)
  have he : ∫ ω, τ (κ 0) ω = 1 := integral_eq_one hX (κ 0)
  simpa [he] using h

end

lemma sum_ite_nth (p : ℕ → Prop) [DecidablePred p] (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (if p k then g k else 0) =
      ∑ m ∈ Finset.range (Nat.count p N), g (Nat.nth p m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.count_succ]
    by_cases hp : p N
    · simp [hp, Finset.sum_range_succ, Nat.nth_count hp]
    · simp [hp]

lemma avg_of_sub (p : ℕ → Prop) [DecidablePred p] (hinf : (Set.ofPred p).Infinite)
    (c : ℕ → ℝ)
    (hc : Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, c (Nat.nth p i)) / m) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range N, if p k then c k - 1 else 0) atTop (𝓝 0) := by
  set b : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, (c (Nat.nth p i) - 1) with hb
  have hb0 : Tendsto (fun m : ℕ => b m / m) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, c (Nat.nth p i)) / m - 1) atTop
        (𝓝 0) := by simpa using hc.sub_const 1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    simp only [hb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    field_simp
  have hcount : Tendsto (fun N => Nat.count p N) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun m => ⟨Nat.nth p m, fun N hN => ?_⟩
    calc m = Nat.count p (Nat.nth p m) := (Nat.count_nth_of_infinite hinf m).symm
      _ ≤ Nat.count p N := Nat.count_monotone p hN
  have hcomp := hb0.comp hcount
  refine squeeze_zero_norm (a := fun N => |b (Nat.count p N) / (Nat.count p N : ℝ)|)
    (fun N => ?_) (by simpa [Function.comp_def] using hcomp.abs)
  rw [sum_ite_nth p (fun k => c k - 1) N, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos (Nat.count p N) with h0 | hpos
  · simp [h0, hb]
  · have hle : (Nat.count p N : ℝ) ≤ N := by exact_mod_cast Nat.count_le p
    have hpos' : (0 : ℝ) < Nat.count p N := by exact_mod_cast hpos
    have hB : (∑ m ∈ Finset.range (Nat.count p N), (c (Nat.nth p m) - 1)) =
        b (Nat.count p N) := rfl
    rw [hB]
    simp only [abs_mul, abs_div, abs_one, Nat.abs_cast]
    calc 1 / (N : ℝ) * |b (Nat.count p N)| = |b (Nat.count p N)| / N := by ring
      _ ≤ |b (Nat.count p N)| / (Nat.count p N : ℝ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hpos' hle

lemma fixed_path {S Ω : Type*} [MeasurableSpace S] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ} {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S} (hX : IsJumpHoldCTMC hΛ ρ Y τ X)
    (p : ℕ → Prop) [DecidablePred p] :
    ∀ᵐ ω, Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range N, if p k then τ k ω - 1 else 0) atTop (𝓝 0) := by
  by_cases hinf : (Set.ofPred p).Infinite
  · filter_upwards [slln_sub hX (Nat.nth p) (Nat.nth_strictMono hinf)] with ω hω
    exact avg_of_sub p hinf (fun k => τ k ω) hω
  · have hfin : (Set.ofPred p).Finite := Set.not_infinite.1 hinf
    obtain ⟨K, hK⟩ := hfin.bddAbove
    refine Filter.Eventually.of_forall fun ω => ?_
    set c : ℝ := ∑ k ∈ Finset.range (K + 1), if p k then τ k ω - 1 else 0
    have hconst : ∀ N, K + 1 ≤ N →
        ∑ k ∈ Finset.range N, (if p k then τ k ω - 1 else 0) = c := by
      intro N hN
      rw [← Finset.sum_range_add_sum_Ico _ hN]
      have : ∑ k ∈ Finset.Ico (K + 1) N, (if p k then τ k ω - 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : K + 1 ≤ k := (Finset.mem_Ico.1 hk).1
        have : ¬ p k := fun hpk => by
          have := hK (show k ∈ Set.ofPred p from hpk)
          omega
        simp [this]
      rw [this, add_zero]
    have h0 : Tendsto (fun N : ℕ => c / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat c
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (K + 1)] with N hN
    rw [hconst N hN]
    ring

lemma sum_div_le_jumpTime {S Ω : Type*} (rate : S → ℝ) (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ)
    (ω : Ω) (L : ℝ) (hrate : ∀ s, 0 < rate s) (hL : ∀ s, rate s ≤ L)
    (hτ : ∀ n, 0 ≤ τ n ω) (n : ℕ) :
    (∑ k ∈ Finset.range n, τ k ω) / L ≤ Stability.jumpTime rate Y τ n ω := by
  induction n with
  | zero => simp [Stability.jumpTime]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_div]
    simp only [Stability.jumpTime]
    exact add_le_add ih (div_le_div_of_nonneg_left (hτ n) (hrate _) (hL _))

lemma rate_bound {S : Type*} [Fintype S] {Λ : S → S → ℝ} (hΛ : IsGenerator Λ) :
    0 < 1 + ∑ s, exitRate Λ s ∧ (∀ s, 0 < exitRate Λ s) ∧
      ∀ s, exitRate Λ s ≤ 1 + ∑ s, exitRate Λ s := by
  have hp : ∀ s, 0 < exitRate Λ s := fun s => hΛ.exit_pos s
  have hs : 0 ≤ ∑ s, exitRate Λ s := Finset.sum_nonneg fun s _ => (hp s).le
  refine ⟨by linarith, hp, fun s => ?_⟩
  have := Finset.single_le_sum (f := fun s => exitRate Λ s) (fun s _ => (hp s).le)
    (Finset.mem_univ s)
  linarith

end F2

theorem clock_pos {S Ω : Type*} [MeasurableSpace S] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ} {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S} (hX : IsJumpHoldCTMC hΛ ρ Y τ X) :
    ∀ᵐ ω, ∀ n, 0 < τ n ω :=
  F2.pos_ae hX

theorem clock_weighted_slln {S Ω : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ} {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S} (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (s : S) :
    ∀ᵐ ω, Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range N, if Y k ω = s then τ k ω - 1 else 0) atTop (𝓝 0) := by
  set Yv : Ω → (ℕ → S) := fun ω n => Y n ω with hYv
  set Tv : Ω → (ℕ → ℝ) := fun ω n => τ n ω with hTv
  have hYm : Measurable Yv := measurable_pi_lambda _ fun n => hX.jump_chain.measurable n
  have hTm : Measurable Tv := measurable_pi_lambda _ hX.clock_measurable
  have hind : IndepFun Yv Tv ℙ := by
    rw [IndepFun_iff_Indep]
    exact hX.clock_indep_jump_chain.symm
  set F : ℕ → (ℕ → S) × (ℕ → ℝ) → ℝ := fun N p => (1 / (N : ℝ)) *
    ∑ k ∈ Finset.range N, if p.1 k = s then p.2 k - 1 else 0 with hF
  have hFm : ∀ N, Measurable (F N) := by
    intro N
    refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
    refine Measurable.ite ?_ ?_ measurable_const
    · have hm : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => p.1 k :=
        (measurable_pi_apply k).comp measurable_fst
      exact hm (MeasurableSet.of_discrete (s := ({s} : Set S)))
    · have hm : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => p.2 k :=
        (measurable_pi_apply k).comp measurable_snd
      exact hm.sub_const 1
  set A : Set ((ℕ → S) × (ℕ → ℝ)) := {p | Tendsto (fun N => F N p) atTop (𝓝 0)} with hA
  have hAm : MeasurableSet A := measurableSet_tendsto (𝓝 0) hFm
  have key : ∀ᵐ q ∂(ℙ : Measure Ω).map (fun ω => (Yv ω, Tv ω)), q ∈ A := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hTm.aemeasurable).1 hind,
      Measure.ae_prod_mem_iff_ae_ae_mem hAm]
    refine Filter.Eventually.of_forall fun y => ?_
    rw [ae_map_iff hTm.aemeasurable (measurable_prodMk_left hAm)]
    exact F2.fixed_path hX (fun k => y k = s)
  exact ae_of_ae_map (hYm.prodMk hTm).aemeasurable key

theorem nonexp_finite {S Ω : Type*} [Fintype S] [MeasurableSpace S] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ} {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S} (hX : IsJumpHoldCTMC hΛ ρ Y τ X) :
    ∀ᵐ ω, Tendsto (fun n => ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ n ω)
      atTop atTop := by
  obtain ⟨hL0, hp, hL⟩ := F2.rate_bound hΛ
  have hslln := F2.slln_sub hX id strictMono_id
  filter_upwards [hslln, F2.pos_ae hX] with ω hω hpos
  have hsum : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, τ k ω) atTop atTop := by
    have h := hω.pos_mul_atTop one_pos tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [id]
    field_simp
  refine tendsto_atTop_mono (fun n => F2.sum_div_le_jumpTime (exitRate Λ) Y τ ω _ hp hL
    (fun k => (hpos k).le) n) ?_
  exact hsum.atTop_div_const hL0

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace ProcessingNetworks.MArP.E7

namespace F3

theorem int_ind_Ico (a b t : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ)) u = min b t - min a t := by
  rw [intervalIntegral.integral_of_le ht, integral_indicator_const _ measurableSet_Ico,
    smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply measurableSet_Ico]
  have key : (volume : Measure ℝ) (Set.Ico a b ∩ Set.Ioc 0 t) = ENNReal.ofReal (min b t - min a t) := by
    apply le_antisymm
    · calc (volume : Measure ℝ) (Set.Ico a b ∩ Set.Ioc 0 t)
          ≤ volume (Set.Icc (min a t) (min b t)) :=
            measure_mono fun u hu => ⟨(min_le_left _ _).trans hu.1.1, le_min hu.1.2.le hu.2.2⟩
        _ = ENNReal.ofReal (min b t - min a t) := Real.volume_Icc
    · calc ENNReal.ofReal (min b t - min a t) = volume (Set.Ioo (min a t) (min b t)) :=
            Real.volume_Ioo.symm
        _ ≤ (volume : Measure ℝ) (Set.Ico a b ∩ Set.Ioc 0 t) := by
            apply measure_mono
            intro u hu
            have h1 : u < b := hu.2.trans_le (min_le_left _ _)
            have h2 : u < t := hu.2.trans_le (min_le_right _ _)
            have h3 : 0 < u := lt_of_le_of_lt (le_min ha ht) hu.1
            rcases min_lt_iff.1 hu.1 with h | h
            · exact ⟨⟨h.le, h1⟩, ⟨h3, h2.le⟩⟩
            · exact absurd h2 (not_lt.2 h.le)
  rw [key, ENNReal.toReal_ofReal (sub_nonneg.2 (min_le_min_right t hab))]

theorem jt_strictMono {S Ω : Type*} {Λ : S → S → ℝ} (hrate : ∀ s, 0 < exitRate Λ s)
    (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ) (ω : Ω) (hpos : ∀ n, 0 < τ n ω) :
    StrictMono (fun k => ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω) := by
  apply strictMono_nat_of_lt_succ
  intro k
  show _ < ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω + τ k ω / exitRate Λ (Y k ω)
  have := div_pos (hpos k) (hrate (Y k ω))
  linarith

end F3

theorem occ_formula {S Ω : Type*} [DecidableEq S] {Λ : S → S → ℝ}
    (hrate : ∀ s, 0 < exitRate Λ s)
    (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ) (X : ℝ → Ω → S) (ω : Ω)
    (hpos : ∀ n, 0 < τ n ω)
    (hpath : ∀ (n : ℕ) (t : ℝ),
      ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ n ω ≤ t →
        t < ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ (n + 1) ω → X t ω = Y n ω)
    (s : S) (N : ℕ) (t : ℝ) (ht0 : 0 ≤ t)
    (htN : t ≤ ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ N ω) :
    occupationTime X s t ω =
      ∑ k ∈ Finset.range N, if Y k ω = s then
        (min (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ (k + 1) ω) t -
          min (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω) t) else 0 := by
  classical
  set σ : ℕ → ℝ := fun k => ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω with hσdef
  have hσ0 : σ 0 = 0 := rfl
  have hmono : StrictMono σ := F3.jt_strictMono hrate Y τ ω hpos
  have hσnn : ∀ k, 0 ≤ σ k := fun k => hσ0 ▸ hmono.monotone (Nat.zero_le k)
  unfold occupationTime
  have hcongr : ∫ u in (0 : ℝ)..t, Set.indicator {u | X u ω = s} (fun _ => (1 : ℝ)) u =
      ∫ u in (0 : ℝ)..t, ∑ k ∈ Finset.range N, (if Y k ω = s then
        Set.indicator (Set.Ico (σ k) (σ (k + 1))) (fun _ => (1 : ℝ)) u else 0) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ σ N := by
      rw [ae_iff]; simp
    filter_upwards [hne] with u hu humem
    rw [Set.uIoc_of_le ht0] at humem
    obtain ⟨hu0, hut⟩ := humem
    have hult : u < σ N := lt_of_le_of_ne (hut.trans htN) hu
    have hex : ∃ m, u < σ m := ⟨N, hult⟩
    have hm : u < σ (Nat.find hex) := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := by
      intro h; rw [h, hσ0] at hm; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hk1 : u < σ (k + 1) := by rw [hk] at hm; exact hm
    have hk2 : σ k ≤ u := not_lt.1 (Nat.find_min hex (by omega))
    have hkN : k < N := by
      have := Nat.find_min' hex hult
      omega
    have hXu : X u ω = Y k ω := hpath k u hk2 hk1
    rw [Finset.sum_eq_single k]
    · by_cases hs : Y k ω = s
      · simp [hXu, hs, hk1, hk2]
      · simp [hXu, hs]
    · intro j _ hjk
      have hnot : u ∉ Set.Ico (σ j) (σ (j + 1)) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hjk with h | h
        · have := hmono.monotone (show j + 1 ≤ k by omega); linarith
        · have := hmono.monotone (show k + 1 ≤ j by omega); linarith
      simp [Set.indicator_of_notMem hnot]
    · intro hk; exact absurd (Finset.mem_range.2 hkN) hk
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases hs : Y k ω = s
    · simp only [hs, if_true]
      exact F3.int_ind_Ico _ _ _ (hσnn k) (hmono.monotone (Nat.le_succ k)) ht0
    · simp [hs]
  · intro k _
    by_cases hs : Y k ω = s
    · simp only [hs, if_true]
      exact ⟨(intervalIntegrable_const.1).indicator measurableSet_Ico,
        (intervalIntegrable_const.2).indicator measurableSet_Ico⟩
    · simp [hs]

theorem jc_formula {S Ω : Type*} [DecidableEq S] {Λ : S → S → ℝ}
    (hrate : ∀ s, 0 < exitRate Λ s)
    (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ) (ω : Ω) (hpos : ∀ n, 0 < τ n ω)
    (s s' : S) (hss : s ≠ s') (N : ℕ) (t : ℝ)
    (htN : t < ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ N ω) :
    jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' t ω =
      ((Finset.range N).filter (fun k =>
        ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ (k + 1) ω ≤ t ∧
          Y k ω = s ∧ Y (k + 1) ω = s')).card := by
  classical
  have hmono := F3.jt_strictMono hrate Y τ ω hpos
  unfold jumpCount
  rw [if_neg hss]
  have hset : {n : ℕ | ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ (n + 1) ω ≤ t ∧
      Y n ω = s ∧ Y (n + 1) ω = s'} = ↑((Finset.range N).filter (fun k =>
        ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ (k + 1) ω ≤ t ∧
          Y k ω = s ∧ Y (k + 1) ω = s')) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1, h2, h3⟩
      have := hmono.lt_iff_lt.1 (lt_of_le_of_lt h1 htN)
      omega
    · rintro ⟨_, h⟩; exact h
  rw [hset, Set.ncard_coe_finset]

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace ProcessingNetworks.MArP.E7

namespace F3

theorem seq_atTop (σ : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : Tendsto (fun N : ℕ => σ N / N) atTop (𝓝 c)) : Tendsto σ atTop atTop := by
  have := h.pos_mul_atTop hc tendsto_natCast_atTop_atTop
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp

theorem minsub_mono (a b t₁ t₂ : ℝ) (hab : a ≤ b) (h : t₁ ≤ t₂) :
    min b t₁ - min a t₁ ≤ min b t₂ - min a t₂ := by
  simp only [min_def]
  split_ifs <;> linarith

theorem sandwich (σ : ℕ → ℝ) (hσ : StrictMono σ) (hσ0 : σ 0 = 0) (c : ℝ) (hc : 0 < c)
    (hσc : Tendsto (fun N : ℕ => σ N / N) atTop (𝓝 c)) (F : ℝ → ℝ)
    (hF : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → F t₁ ≤ F t₂) (hF0 : ∀ t, 0 ≤ t → 0 ≤ F t) (a : ℝ)
    (hFa : Tendsto (fun N : ℕ => F (σ N) / N) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ => (1 / t) * F t) atTop (𝓝 (a / c)) := by
  have hσinf := seq_atTop σ c hc hσc
  have hσnn : ∀ n, 0 ≤ σ n := fun n => hσ0 ▸ hσ.monotone (Nat.zero_le n)
  have hσpos : ∀ n, 1 ≤ n → 0 < σ n := fun n hn => hσ0 ▸ hσ (by omega)
  have hσc1 : Tendsto (fun N : ℕ => σ (N + 1) / ((N : ℝ) + 1)) atTop (𝓝 c) := by
    refine (hσc.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp [Function.comp]
  have hFa1 : Tendsto (fun N : ℕ => F (σ (N + 1)) / ((N : ℝ) + 1)) atTop (𝓝 a) := by
    refine (hFa.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp [Function.comp]
  have hr1 : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hr2 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp
  have L1 : Tendsto (fun N : ℕ => F (σ N) / σ (N + 1)) atTop (𝓝 (a / c)) := by
    have := (hFa.mul (hσc1.inv₀ hc.ne')).mul hr1
    rw [show a / c = a * c⁻¹ * 1 by ring]
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h2 : σ (N + 1) ≠ 0 := (hσpos _ (by omega)).ne'
    have h3 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have L2 : Tendsto (fun N : ℕ => F (σ (N + 1)) / σ N) atTop (𝓝 (a / c)) := by
    have := (hFa1.mul (hσc.inv₀ hc.ne')).mul hr2
    rw [show a / c = a * c⁻¹ * 1 by ring]
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h2 : σ N ≠ 0 := (hσpos _ hN).ne'
    have h3 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 L1 ε hε
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 L2 ε hε
  refine ⟨σ (max (max N1 N2) 1 + 1), fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le (hσpos _ (by omega)) ht
  have hex : ∃ m, t < σ m := (hσinf.eventually_gt_atTop t).exists
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, hσ0] at this
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hn1 : t < σ (n + 1) := by
    have := Nat.find_spec hex
    rw [hn] at this
    exact this
  have hn2 : σ n ≤ t := not_lt.1 (Nat.find_min hex (by omega))
  have hnN : max (max N1 N2) 1 ≤ n := by
    have : σ (max (max N1 N2) 1 + 1) < σ (n + 1) := lt_of_le_of_lt ht hn1
    have := hσ.lt_iff_lt.1 this
    omega
  have hσn : 0 < σ n := hσpos n (by omega)
  have hlo : F (σ n) / σ (n + 1) ≤ (1 / t) * F t := by
    rw [one_div_mul_eq_div]
    calc F (σ n) / σ (n + 1) ≤ F (σ n) / t :=
          div_le_div_of_nonneg_left (hF0 _ (hσnn n)) ht0 hn1.le
      _ ≤ F t / t := div_le_div_of_nonneg_right (hF _ _ (hσnn n) hn2) ht0.le
  have hhi : (1 / t) * F t ≤ F (σ (n + 1)) / σ n := by
    rw [one_div_mul_eq_div]
    calc F t / t ≤ F (σ (n + 1)) / t := div_le_div_of_nonneg_right (hF _ _ ht0.le hn1.le) ht0.le
      _ ≤ F (σ (n + 1)) / σ n := div_le_div_of_nonneg_left (hF0 _ (hσnn _)) hσn hn2
  have e1 := hN1 n (by omega)
  have e2 := hN2 n (by omega)
  rw [Real.dist_eq, abs_lt] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem jt_strictMono4 {S Ω : Type*} {Λ : S → S → ℝ} (hrate : ∀ s, 0 < exitRate Λ s)
    (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ) (ω : Ω) (hpos : ∀ n, 0 < τ n ω) :
    StrictMono (fun k => ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω) := by
  apply strictMono_nat_of_lt_succ
  intro k
  show _ < ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω + τ k ω / exitRate Λ (Y k ω)
  have := div_pos (hpos k) (hrate (Y k ω))
  linarith

end F3

theorem ctmc_slln_finite {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {Λ : S → S → ℝ} (hΛ : IsGenerator Λ) (ρ : PMF S)
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S} (hX : IsJumpHoldCTMC hΛ ρ Y τ X)
    (hirr : ProcessingNetworks.Stability.Irreducible (jumpMatrix hΛ)) (π : PMF S)
    (hπ : ProcessingNetworks.Stability.IsStationaryDistribution (jumpMatrix hΛ) (exitRate Λ) π) :
    ∀ᵐ ω, (∀ s, Tendsto (fun t : ℝ => (1 / t) * occupationTime X s t ω) atTop
        (𝓝 (π s).toReal)) ∧
      (∀ s s', s ≠ s' → Tendsto (fun t : ℝ => (1 / t) *
        (jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' t ω : ℝ))
          atTop (𝓝 ((π s).toReal * Λ s s'))) := by
  have hrate : ∀ s, 0 < exitRate Λ s := fun s => hΛ.exit_pos s
  obtain ⟨hZ, hinv⟩ := ctmc_stationary_to_jump hΛ π hπ
  set Z := ∑ x, (π x).toReal * exitRate Λ x with hZdef
  set ν : S → ℝ := fun x => (π x).toReal * exitRate Λ x / Z with hνdef
  have hν0 : ∀ x, 0 ≤ ν x := fun x =>
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hrate x).le) hZ.le
  have hν1 : ∑ x, ν x = 1 := by
    simp only [hνdef, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hνG : ∀ y, ∑ x, ν x * (jumpMatrix hΛ x y).toReal = ν y := by
    intro y
    simp only [hνdef]
    rw [← hinv y, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hπsum : ∑ x, (π x).toReal = 1 := by
    have h1 := PMF.tsum_coe π
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top π x), h1]
    simp
  have E1 := jump_freq (jumpMatrix hΛ) hirr ν hν0 hν1 hνG ρ Y hX.jump_chain
  have E2 : ∀ᵐ ω, ∀ s, Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range N, if Y k ω = s then τ k ω - 1 else 0) atTop (𝓝 0) :=
    ae_all_iff.2 fun s => clock_weighted_slln hX s
  have E3 := clock_pos hX
  filter_upwards [E1, E2, E3, hX.sample_path] with ω h1 h2 h3 h4
  obtain ⟨hV, hP⟩ := h1
  set σ : ℕ → ℝ := fun k => ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ k ω
    with hσdef
  have hσ0 : σ 0 = 0 := rfl
  have hσS : ∀ n, σ (n + 1) = σ n + τ n ω / exitRate Λ (Y n ω) := fun n => rfl
  have hmono : StrictMono σ := F3.jt_strictMono4 hrate Y τ ω h3
  have hσnn : ∀ n, 0 ≤ σ n := fun n => hσ0 ▸ hmono.monotone (Nat.zero_le n)
  have hW : ∀ s, Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ k ∈ Finset.range N, if Y k ω = s then τ k ω else 0) atTop (𝓝 (ν s)) := by
    intro s
    have := (h2 s).add (hV s)
    rw [zero_add] at this
    refine this.congr fun N => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  have hσsum : ∀ N, σ N = ∑ s, (1 / exitRate Λ s) *
      ∑ k ∈ Finset.range N, if Y k ω = s then τ k ω else 0 := by
    intro N
    induction N with
    | zero => simp [hσ0]
    | succ n ih =>
      rw [hσS n, ih]
      simp only [Finset.sum_range_succ, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (Y n ω) (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [if_true]
      ring
  set c := ∑ s, 1 / exitRate Λ s * ν s with hcdef
  have hc_eq : c = 1 / Z := by
    rw [hcdef, show (1 : ℝ) / Z = (∑ x, (π x).toReal) / Z by rw [hπsum], Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hνdef]
    field_simp [(hrate x).ne']
  have hc : 0 < c := by rw [hc_eq]; positivity
  have hσc : Tendsto (fun N : ℕ => σ N / N) atTop (𝓝 c) := by
    have := tendsto_finsetSum Finset.univ (fun s _ => (hW s).const_mul (1 / exitRate Λ s))
    refine this.congr fun N => ?_
    rw [hσsum N, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hσinf := F3.seq_atTop σ c hc hσc
  have hNex : ∀ t : ℝ, ∃ N, t < σ N := fun t => (hσinf.eventually_gt_atTop t).exists
  constructor
  · intro s
    have hocc : ∀ N t, 0 ≤ t → t ≤ σ N → occupationTime X s t ω =
        ∑ k ∈ Finset.range N, if Y k ω = s then (min (σ (k + 1)) t - min (σ k) t) else 0 :=
      fun N t ht htN => occ_formula hrate Y τ X ω h3 h4 s N t ht htN
    have hmonoF : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ →
        occupationTime X s t₁ ω ≤ occupationTime X s t₂ ω := by
      intro t₁ t₂ h1' h12
      obtain ⟨N, hN⟩ := hNex t₂
      rw [hocc N t₁ h1' (by linarith), hocc N t₂ (by linarith) hN.le]
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · exact F3.minsub_mono _ _ _ _ (hmono.monotone (Nat.le_succ k)) h12
      · exact le_rfl
    have hF0 : ∀ t, 0 ≤ t → 0 ≤ occupationTime X s t ω := by
      intro t ht
      obtain ⟨N, hN⟩ := hNex t
      rw [hocc N t ht hN.le]
      apply Finset.sum_nonneg
      intro k _
      split_ifs
      · exact sub_nonneg.2 (min_le_min_right _ (hmono.monotone (Nat.le_succ k)))
      · exact le_rfl
    have hval : ∀ N, occupationTime X s (σ N) ω = (1 / exitRate Λ s) *
        ∑ k ∈ Finset.range N, if Y k ω = s then τ k ω else 0 := by
      intro N
      rw [hocc N (σ N) (hσnn N) le_rfl, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k + 1 ≤ N := Finset.mem_range.1 hk
      rw [min_eq_left (hmono.monotone hk'), min_eq_left (hmono.monotone (by omega : k ≤ N))]
      split_ifs with hs
      · rw [hσS k, hs]; ring
      · simp
    have hFa : Tendsto (fun N : ℕ => occupationTime X s (σ N) ω / N) atTop
        (𝓝 (1 / exitRate Λ s * ν s)) := by
      refine ((hW s).const_mul (1 / exitRate Λ s)).congr fun N => ?_
      rw [hval N]
      ring
    have key : 1 / exitRate Λ s * ν s / c = (π s).toReal := by
      rw [hc_eq]
      simp only [hνdef]
      field_simp [(hrate s).ne', hZ.ne']
    rw [← key]
    exact F3.sandwich σ hmono hσ0 c hc hσc (fun t => occupationTime X s t ω) hmonoF hF0 _ hFa
  · intro s s' hss
    have hjc : ∀ N t, t < σ N →
        jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' t ω =
          ((Finset.range N).filter (fun k => σ (k + 1) ≤ t ∧ Y k ω = s ∧ Y (k + 1) ω = s')).card :=
      fun N t htN => jc_formula hrate Y τ ω h3 s s' hss N t htN
    have hmonoF : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ →
        (jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' t₁ ω : ℝ) ≤
          jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' t₂ ω := by
      intro t₁ t₂ _ h12
      obtain ⟨N, hN⟩ := hNex t₂
      rw [hjc N t₁ (by linarith), hjc N t₂ hN]
      exact_mod_cast Finset.card_le_card (fun k hk => by
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1.trans h12, hk.2.2⟩)
    have hval : ∀ N : ℕ,
        (jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' (σ N) ω : ℝ) =
          ∑ k ∈ Finset.range N, if Y k ω = s ∧ Y (k + 1) ω = s' then (1 : ℝ) else 0 := by
      intro N
      rw [hjc (N + 1) (σ N) (hmono (Nat.lt_succ_self N)), Finset.sum_boole]
      congr 2
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h5, h6⟩
        exact ⟨by have := hmono.le_iff_le.1 h5; omega, h6⟩
      · rintro ⟨h5, h6⟩
        exact ⟨by omega, hmono.monotone (by omega), h6⟩
    have hFa : Tendsto (fun N : ℕ =>
        (jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ) s s' (σ N) ω : ℝ) / N)
        atTop (𝓝 (ν s * (jumpMatrix hΛ s s').toReal)) := by
      refine (hP s s').congr fun N => ?_
      rw [hval N]
      ring
    have key : ν s * (jumpMatrix hΛ s s').toReal / c = (π s).toReal * Λ s s' := by
      rw [hc_eq, jumpMatrix_toReal, if_neg (Ne.symm hss)]
      simp only [hνdef]
      field_simp [(hrate s).ne', hZ.ne']
    rw [← key]
    exact F3.sandwich σ hmono hσ0 c hc hσc _ hmonoF (fun t _ => Nat.cast_nonneg _) _ hFa

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ProcessingNetworks.MArP.E7

namespace F4

open Real
open scoped Nat

lemma pk_succ (r : ℝ≥0) (n : ℕ) :
    exp (-(r:ℝ)) * (r:ℝ) ^ (n + 1) / ((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ) =
      (r:ℝ) * (exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ)) := by
  rw [Nat.factorial_succ]; push_cast
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma hs1 (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * (n : ℝ)) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro n
  have := pk_succ r n
  push_cast at this ⊢
  linarith

lemma hs2 (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * ((n : ℝ) * ((n:ℝ) - 1)))
    ((r:ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp [Finset.sum_range_succ]
  have h := (hasSum_one_poissonMeasure r).mul_left ((r:ℝ) ^ 2)
  rw [mul_one] at h
  refine h.congr_fun ?_
  intro n
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma hs_sq (r : ℝ≥0) : HasSum (fun n : ℕ => exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * (n : ℝ) ^ 2)
    ((r:ℝ) ^ 2 + r) := by
  refine ((hs2 r).add (hs1 r)).congr_fun ?_
  intro n; ring

lemma real_of_nat_limit (f : ℝ → ℝ) (hmono : MonotoneOn f (Set.Ici 0)) (h0 : f 0 = 0) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 c)) :
    Tendsto (fun u : ℝ => f u / u) atTop (𝓝 c) := by
  have fnn : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => h0 ▸ hmono (le_refl (0:ℝ)) hx hx
  have hL : Tendsto (fun n : ℕ => f n / ((n:ℝ) + 1)) atTop (𝓝 c) := by
    have h1 := hc.mul (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    field_simp
  have hU : Tendsto (fun n : ℕ => f ((n:ℝ) + 1) / n) atTop (𝓝 c) := by
    have hs : Tendsto (fun n : ℕ => f ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 c) :=
      hc.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_add (1:ℝ)
    have h1 := hs.mul h2
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have hfl : Tendsto (fun u : ℝ => ⌊u⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL.comp hfl) (hU.comp hfl) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    simp only [Function.comp]
    have hu0 : 0 < u := by linarith
    have hm0 : (0:ℝ) ≤ ⌊u⌋₊ := Nat.cast_nonneg _
    have hmu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hum : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hfm := fnn _ hm0
    calc f ⌊u⌋₊ / ((⌊u⌋₊ : ℝ) + 1) ≤ f ⌊u⌋₊ / u :=
          div_le_div_of_nonneg_left hfm hu0 hum.le
      _ ≤ f u / u := div_le_div_of_nonneg_right (hmono hm0 hu0.le hmu) hu0.le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    simp only [Function.comp]
    have hu0 : 0 < u := by linarith
    have hm1 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hu
    have hmu : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hum : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hfm := fnn ((⌊u⌋₊ : ℝ) + 1) (by positivity)
    calc f u / u ≤ f ((⌊u⌋₊ : ℝ) + 1) / u :=
          div_le_div_of_nonneg_right (hmono hu0.le (Set.mem_Ici.mpr (by positivity)) hum.le) hu0.le
      _ ≤ f ((⌊u⌋₊ : ℝ) + 1) / ⌊u⌋₊ := div_le_div_of_nonneg_left hfm (by linarith) hmu

lemma lintegral_sq_poisson (r : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ^ 2 ∂((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) =
      ENNReal.ofReal ((r:ℝ) ^ 2 + r) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  rw [← (hs_sq r).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs_sq r).summable]
  congr 1; funext n
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  rfl

lemma nat_slln {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℝ≥0) (N : Ω → ℝ → ℝ) (hN : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ r N) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => N ω n / n) atTop (𝓝 (r : ℝ)) := by
  set X : ℕ → Ω → ℝ := fun i ω => N ω ((i:ℝ) + 1) - N ω i with hX
  have hind : iIndepFun X ℙ := by
    have h := hN.2.2.2.2.1.nat (t := fun i : ℕ => (i : ℝ≥0)) Nat.mono_cast
    convert h using 2 with i
    funext ω
    simp [hX]
  have hlaw : ∀ i, HasLaw (X i) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) ℙ := by
    intro i
    have h := hN.2.2.2.2.2 i ((i:ℝ) + 1) (Nat.cast_nonneg _) (by linarith)
    have e : ((i:ℝ) + 1 - i) = 1 := by ring
    rw [e, Real.toNNReal_one, mul_one] at h
    exact h
  have hi : Integrable (fun x : ℝ => x) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    rw [integrable_poissonMeasure_iff]
    refine (hs1 r).summable.congr fun n => ?_
    simp
  have hint : Integrable (X 0) ℙ := by
    rw [← (hlaw 0).map_eq] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable (hlaw 0).aemeasurable).mp hi
  have hmean : ℙ[X 0] = (r : ℝ) := by
    rw [(hlaw 0).integral_eq, integral_map (by fun_prop) (by fun_prop), integral_poissonMeasure]
    simpa [smul_eq_mul] using (hs1 r).tsum_eq
  have hsl := strong_law_ae X hint (fun i j hij => hind.indepFun hij)
    (fun i => ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable, by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩)
  filter_upwards [hsl] with ω hω
  rw [hmean] at hω
  refine hω.congr fun n => ?_
  have hsum : ∑ i ∈ Finset.range n, X i ω = N ω n := by
    have := Finset.sum_range_sub (fun i : ℕ => N ω (i : ℝ)) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hN.1 ω, sub_zero] at this
    rw [← this]
  rw [hsum, smul_eq_mul, div_eq_inv_mul]
end F4

theorem poisson_slln {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℝ≥0) (N : Ω → ℝ → ℝ) (hN : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ r N) :
    ∀ᵐ ω, Tendsto (fun u : ℝ => N ω u / u) atTop (𝓝 (r : ℝ)) := by
  filter_upwards [F4.nat_slln r N hN] with ω hω
  exact F4.real_of_nat_limit (N ω) (hN.2.2.1 ω) (hN.1 ω) r hω

theorem poisson_sq {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (r : ℝ≥0) (N : Ω → ℝ → ℝ) (hN : RankBasedSDI.LoadBalancing.IsPoissonProcess ℙ r N)
    (u : ℝ) (hu : 0 ≤ u) :
    ∫⁻ ω, ENNReal.ofReal (N ω u) ^ 2 ≤ ENNReal.ofReal (((r : ℝ) * u) ^ 2 + (r : ℝ) * u) := by
  have hlaw := hN.2.2.2.2.2 0 u le_rfl hu
  have e : (fun ω => N ω u - N ω 0) = fun ω => N ω u := by
    funext ω; rw [hN.1 ω, sub_zero]
  rw [e, sub_zero] at hlaw
  rw [hlaw.lintegral_comp (f := fun x => ENNReal.ofReal x ^ 2) (by fun_prop),
    F4.lintegral_sq_poisson]
  have : ((r * Real.toNNReal u : NNReal) : ℝ) = (r:ℝ) * u := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hu]
  rw [this]

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ProcessingNetworks.MArP.E7

namespace F2J

lemma asum (K : ℕ) :
    Summable (fun j : ℕ => ((2 * (K + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) ∧
      ∑' j : ℕ, ((2 * (K + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 1) = 2 * K + 3 := by
  have h1 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := summable_geometric_two
  have h2 : Summable (fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  have heq : (fun j : ℕ => ((2 * (K + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) =
      fun j : ℕ => ((2 * K + 1) / 2) * (1 / 2 : ℝ) ^ j + (j : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j; push_cast; ring
  rw [heq]
  refine ⟨(h1.mul_left _).add h2, ?_⟩
  rw [(h1.mul_left _).tsum_add h2, tsum_mul_left, tsum_geometric_two,
    tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)]
  norm_num
  ring

lemma sq_le_tsum (N K : ℕ) :
    ((N : ℝ≥0∞)) ^ 2 ≤ (K : ℝ≥0∞) ^ 2 +
      ∑' j : ℕ, ((2 * (K + j) + 1 : ℕ) : ℝ≥0∞) * (if K + j + 1 ≤ N then 1 else 0) := by
  by_cases hNK : N ≤ K
  · refine le_trans ?_ le_self_add
    gcongr
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hNK)
    have hid : ∀ r : ℕ, (K + r) ^ 2 = K ^ 2 + ∑ j ∈ Finset.range r, (2 * (K + j) + 1) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ← add_assoc (K ^ 2), ← ih]; ring
    have hc : ((K + r : ℕ) : ℝ≥0∞) ^ 2 =
        (K : ℝ≥0∞) ^ 2 + ∑ j ∈ Finset.range r, ((2 * (K + j) + 1 : ℕ) : ℝ≥0∞) := by
      have := congrArg (fun n : ℕ => (n : ℝ≥0∞)) (hid r)
      push_cast at this ⊢
      exact this
    rw [hc]
    gcongr
    calc ∑ j ∈ Finset.range r, ((2 * (K + j) + 1 : ℕ) : ℝ≥0∞)
        = ∑ j ∈ Finset.range r, ((2 * (K + j) + 1 : ℕ) : ℝ≥0∞) *
            (if K + j + 1 ≤ K + r then 1 else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have : K + j + 1 ≤ K + r := by have := Finset.mem_range.1 hj; omega
          simp [this]
      _ ≤ _ := ENNReal.sum_le_tsum _

lemma jt_strictMono {S Ω : Type*} (rate : S → ℝ) (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ) (ω : Ω)
    (hrate : ∀ s, 0 < rate s) (hpos : ∀ n, 0 < τ n ω) :
    StrictMono (fun n => Stability.jumpTime rate Y τ n ω) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [Stability.jumpTime]
  have := div_pos (hpos n) (hrate (Y n ω))
  linarith

lemma sum_div_le_jumpTime {S Ω : Type*} (rate : S → ℝ) (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ)
    (ω : Ω) (L : ℝ) (hrate : ∀ s, 0 < rate s) (hL : ∀ s, rate s ≤ L)
    (hτ : ∀ n, 0 ≤ τ n ω) (n : ℕ) :
    (∑ k ∈ Finset.range n, τ k ω) / L ≤ Stability.jumpTime rate Y τ n ω := by
  induction n with
  | zero => simp [Stability.jumpTime]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_div]
    simp only [Stability.jumpTime]
    exact add_le_add ih (div_le_div_of_nonneg_left (hτ n) (hrate _) (hL _))

lemma count_le {S Ω : Type*} [Fintype S] (rate : S → ℝ) (Y : ℕ → Ω → S) (τ : ℕ → Ω → ℝ)
    (ω : Ω) (hrate : ∀ s, 0 < rate s) (hpos : ∀ n, 0 < τ n ω) (u : ℝ) (m : ℕ)
    (hm : u < Stability.jumpTime rate Y τ m ω) :
    ∑ s, ∑ s', jumpCount Y (Stability.jumpTime rate Y τ) s s' u ω ≤ m - 1 := by
  classical
  have hsm := jt_strictMono rate Y τ ω hrate hpos
  have hsub : ∀ s s', jumpCount Y (Stability.jumpTime rate Y τ) s s' u ω ≤
      ((Finset.range (m - 1)).filter (fun n => Y n ω = s ∧ Y (n + 1) ω = s')).card := by
    intro s s'
    unfold jumpCount
    split_ifs with h
    · exact Nat.zero_le _
    · rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun n hn => ?_) (Finset.finite_toSet _)
      obtain ⟨h1, h2, h3⟩ := hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, h2, h3⟩
      have : n + 1 < m := hsm.lt_iff_lt.1 (lt_of_le_of_lt h1 hm)
      omega
  calc ∑ s, ∑ s', jumpCount Y (Stability.jumpTime rate Y τ) s s' u ω
      ≤ ∑ s, ∑ s', ((Finset.range (m - 1)).filter
          (fun n => Y n ω = s ∧ Y (n + 1) ω = s')).card :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => hsub s s'
    _ = ∑ p : S × S, ((Finset.range (m - 1)).filter
          (fun n => (Y n ω, Y (n + 1) ω) = p)).card := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
        congr 1
        ext n
        simp [Prod.ext_iff]
    _ = (Finset.range (m - 1)).card :=
        (Finset.card_eq_sum_card_fiberwise (fun n _ => Finset.mem_univ _)).symm
    _ = m - 1 := Finset.card_range _

section
variable {S Ω : Type*} [MeasurableSpace S] [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ} {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S}

lemma le_zero_null (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) :
    ℙ {ω | τ n ω ≤ 0} = 0 := by
  have h1 := hX.clock_exp n 0 le_rfl
  simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h1
  have hm : MeasurableSet {ω | 0 < τ n ω} :=
    measurableSet_lt measurable_const (hX.clock_measurable n)
  have hc := prob_compl_eq_one_sub (μ := (ℙ : Measure Ω)) hm
  rw [h1, tsub_self] at hc
  have : {ω | τ n ω ≤ 0} = {ω | 0 < τ n ω}ᶜ := by ext ω; simp [not_lt]
  rw [this, hc]

lemma pos_ae (hX : IsJumpHoldCTMC hΛ ρ Y τ X) : ∀ᵐ ω, ∀ n, 0 < τ n ω := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  simpa [not_lt] using le_zero_null hX n

lemma integral_exp_neg_interval (x : ℝ) : ∫ t in (0 : ℝ)..x, Real.exp (-t) = 1 - Real.exp (-x) := by
  rw [intervalIntegral.integral_comp_neg (fun t => Real.exp t), integral_exp]
  simp

lemma mgf_half (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-τ n ω)) = ENNReal.ofReal (1 / 2) := by
  have hnn : 0 ≤ᵐ[ℙ] τ n := by
    filter_upwards [pos_ae hX] with ω hω using (hω n).le
  have hb := lintegral_comp_eq_lintegral_meas_lt_mul (ℙ : Measure Ω) hnn
    (hX.clock_measurable n).aemeasurable (g := fun t => Real.exp (-t))
    (fun t _ => (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
  simp only [integral_exp_neg_interval] at hb
  have hr : ∫⁻ t in Set.Ioi (0 : ℝ), ℙ {a : Ω | t < τ n a} * ENNReal.ofReal (Real.exp (-t)) =
      ENNReal.ofReal (1 / 2) := by
    have : ∫⁻ t in Set.Ioi (0 : ℝ), ℙ {a : Ω | t < τ n a} * ENNReal.ofReal (Real.exp (-t)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hX.clock_exp n t (le_of_lt ht), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      ring_nf
    rw [this, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
      norm_num
    · exact exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2)
    · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  rw [hr] at hb
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (-τ n ω)) := by
    have := hX.clock_measurable n
    fun_prop
  have hsum : (∫⁻ ω, ENNReal.ofReal (Real.exp (-τ n ω))) +
      ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-τ n ω)) = 1 := by
    have hadd := lintegral_add_left (μ := (ℙ : Measure Ω)) hmeas (fun ω => ENNReal.ofReal (1 - Real.exp (-τ n ω)))
    rw [← hadd]
    have : (fun ω => ENNReal.ofReal (Real.exp (-τ n ω)) + ENNReal.ofReal (1 - Real.exp (-τ n ω)))
        =ᵐ[ℙ] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hnn] with ω hω
      have h1 : Real.exp (-τ n ω) ≤ 1 := Real.exp_le_one_iff.2 (by simpa using hω)
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
      simp
    rw [lintegral_congr_ae this]
    simp
  rw [hb] at hsum
  have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [← h2] at hsum
  exact (ENNReal.add_left_inj (ENNReal.ofReal_ne_top (r := 1 / 2))).1 hsum

lemma chernoff (hX : IsJumpHoldCTMC hΛ ρ Y τ X) (m : ℕ) (v : ℝ) :
    ℙ {ω | ∑ k ∈ Finset.range m, τ k ω ≤ v} ≤
      ENNReal.ofReal (Real.exp v * (1 / 2) ^ m) := by
  have hSm : Measurable fun ω => ∑ k ∈ Finset.range m, τ k ω :=
    Finset.measurable_sum _ fun k _ => hX.clock_measurable k
  have hset : MeasurableSet {ω | ∑ k ∈ Finset.range m, τ k ω ≤ v} :=
    measurableSet_le hSm measurable_const
  rw [← lintegral_indicator_one hset]
  have hpt : ∀ ω, Set.indicator {ω | ∑ k ∈ Finset.range m, τ k ω ≤ v} 1 ω ≤
      ENNReal.ofReal (Real.exp v) *
        ∏ k ∈ Finset.range m, ENNReal.ofReal (Real.exp (-τ k ω)) := by
    intro ω
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add,
      Finset.sum_neg_distrib]
    by_cases h : ∑ k ∈ Finset.range m, τ k ω ≤ v
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∑ k ∈ Finset.range m, τ k ω ≤ v} from h)]
      simp only [Pi.one_apply]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∑ k ∈ Finset.range m, τ k ω ≤ v} from h)]
      exact bot_le
  have hind : iIndepFun (fun k ω => ENNReal.ofReal (Real.exp (-τ k ω))) ℙ :=
    hX.clock_iid.comp (fun _ x => ENNReal.ofReal (Real.exp (-x))) (fun _ => by fun_prop)
  calc ∫⁻ ω, Set.indicator {ω | ∑ k ∈ Finset.range m, τ k ω ≤ v} 1 ω
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp v) *
          ∏ k ∈ Finset.range m, ENNReal.ofReal (Real.exp (-τ k ω)) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp v) *
          ∏ k ∈ Finset.range m, ∫⁻ ω, ENNReal.ofReal (Real.exp (-τ k ω)) := by
        rw [lintegral_const_mul _ (Finset.measurable_prod _ fun k _ => by
          have := hX.clock_measurable k
          fun_prop)]
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range m)
          (fun k ω => ENNReal.ofReal (Real.exp (-τ k ω))) hind (fun k => by
            have := hX.clock_measurable k
            fun_prop)]
    _ = ENNReal.ofReal (Real.exp v * (1 / 2) ^ m) := by
        simp only [mgf_half hX, Finset.prod_const, Finset.card_range]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by norm_num)]

end

end F2J

theorem jumps_sq {S Ω : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {Λ : S → S → ℝ}
    {hΛ : IsGenerator Λ} {ρ : PMF S}
    {Y : ℕ → Ω → S} {τ : ℕ → Ω → ℝ} {X : ℝ → Ω → S} (hX : IsJumpHoldCTMC hΛ ρ Y τ X) :
    ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u →
      ∫⁻ ω, ((∑ s, ∑ s', jumpCount Y (ProcessingNetworks.Stability.jumpTime (exitRate Λ) Y τ)
        s s' u ω : ℕ) : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (C * (1 + u) ^ 2) := by
  have hp : ∀ s, 0 < exitRate Λ s := fun s => hΛ.exit_pos s
  set L : ℝ := 1 + ∑ s, exitRate Λ s with hLdef
  have hL0 : 0 < L := by
    have : 0 ≤ ∑ s, exitRate Λ s := Finset.sum_nonneg fun s _ => (hp s).le
    linarith
  have hL : ∀ s, exitRate Λ s ≤ L := fun s => by
    have := Finset.single_le_sum (f := fun s => exitRate Λ s) (fun s _ => (hp s).le)
      (Finset.mem_univ s)
    linarith
  refine ⟨4 * (L + 1) ^ 2 + 2, fun u hu => ?_⟩
  set v : ℝ := L * u with hv
  have hv0 : 0 ≤ v := mul_nonneg hL0.le hu
  set K : ℕ := ⌈2 * v⌉₊ with hK
  set Ssum : ℕ → Ω → ℝ := fun m ω => ∑ k ∈ Finset.range m, τ k ω with hSsum
  set Ncnt : Ω → ℕ := fun ω => ∑ s, ∑ s',
    jumpCount Y (Stability.jumpTime (exitRate Λ) Y τ) s s' u ω with hNcnt
  have hinc : ∀ ω, (∀ n, 0 < τ n ω) → ∀ m, 1 ≤ m → m ≤ Ncnt ω → Ssum m ω ≤ v := by
    intro ω hpos m hm1 hmN
    have hσ : Stability.jumpTime (exitRate Λ) Y τ m ω ≤ u := by
      by_contra hcon
      push Not at hcon
      have := F2J.count_le (exitRate Λ) Y τ ω hp hpos u m hcon
      simp only [hNcnt] at hmN
      omega
    have h2 := F2J.sum_div_le_jumpTime (exitRate Λ) Y τ ω L hp hL (fun k => (hpos k).le) m
    rw [div_le_iff₀ hL0] at h2
    calc Ssum m ω ≤ Stability.jumpTime (exitRate Λ) Y τ m ω * L := h2
      _ ≤ u * L := mul_le_mul_of_nonneg_right hσ hL0.le
      _ = v := by rw [hv]; ring
  set c : ℕ → ℝ≥0∞ := fun j => ((2 * (K + j) + 1 : ℕ) : ℝ≥0∞) with hc
  have hSm : ∀ m, Measurable (Ssum m) := fun m =>
    Finset.measurable_sum _ fun k _ => hX.clock_measurable k
  have hsetm : ∀ m, MeasurableSet {ω | Ssum m ω ≤ v} := fun m =>
    measurableSet_le (hSm m) measurable_const
  have step1 : ∫⁻ ω, ((Ncnt ω : ℕ) : ℝ≥0∞) ^ 2 ≤ ∫⁻ ω, ((K : ℝ≥0∞) ^ 2 +
      ∑' j, c j * Set.indicator {ω | Ssum (K + j + 1) ω ≤ v} 1 ω) := by
    refine lintegral_mono_ae ?_
    filter_upwards [F2J.pos_ae hX] with ω hpos
    refine (F2J.sq_le_tsum (Ncnt ω) K).trans ?_
    refine add_le_add_right (ENNReal.tsum_le_tsum fun j => mul_le_mul_right ?_ _) _
    split_ifs with h
    · have := hinc ω hpos (K + j + 1) (by omega) h
      rw [Set.indicator_of_mem (show ω ∈ {ω | Ssum (K + j + 1) ω ≤ v} from this)]
      simp
    · exact bot_le
  have step2 : ∫⁻ ω, ((K : ℝ≥0∞) ^ 2 +
      ∑' j, c j * Set.indicator {ω | Ssum (K + j + 1) ω ≤ v} 1 ω) =
      (K : ℝ≥0∞) ^ 2 + ∑' j, c j * ℙ {ω | Ssum (K + j + 1) ω ≤ v} := by
    refine (lintegral_add_left (μ := (ℙ : Measure Ω)) (measurable_const (a := (K : ℝ≥0∞) ^ 2))
      (fun ω => ∑' j, c j * Set.indicator {ω | Ssum (K + j + 1) ω ≤ v} 1 ω)).trans ?_
    rw [lintegral_const, measure_univ, mul_one, lintegral_tsum (fun j =>
      ((measurable_one.indicator (hsetm _)).const_mul (c j)).aemeasurable)]
    congr 1
    refine tsum_congr fun j => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator (hsetm _)), lintegral_indicator_one (hsetm _)]
  have hev : Real.exp v * (1 / 2 : ℝ) ^ K ≤ 1 := by
    have h1 : v ≤ (K : ℝ) * (1 / 2) := by
      have := Nat.le_ceil (2 * v)
      rw [← hK] at this
      linarith
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]
    have h4 : Real.exp v ≤ 2 ^ K := by
      calc Real.exp v ≤ Real.exp ((K : ℝ) * (1 / 2)) := Real.exp_le_exp.2 h1
        _ = Real.exp (1 / 2) ^ K := Real.exp_nat_mul _ _
        _ ≤ 2 ^ K := pow_le_pow_left₀ (Real.exp_pos _).le h2 K
    calc Real.exp v * (1 / 2 : ℝ) ^ K ≤ 2 ^ K * (1 / 2 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  set a : ℕ → ℝ := fun j => ((2 * (K + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 1) with ha
  have step3 : ∀ j, c j * ℙ {ω | Ssum (K + j + 1) ω ≤ v} ≤ ENNReal.ofReal (a j) := by
    intro j
    have hch := F2J.chernoff hX (K + j + 1) v
    calc c j * ℙ {ω | Ssum (K + j + 1) ω ≤ v}
        ≤ c j * ENNReal.ofReal (Real.exp v * (1 / 2) ^ (K + j + 1)) := mul_le_mul_right hch _
      _ ≤ ENNReal.ofReal (a j) := by
        rw [show c j = ENNReal.ofReal (((2 * (K + j) + 1 : ℕ) : ℝ)) by
          rw [ENNReal.ofReal_natCast]]
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [show K + j + 1 = K + (j + 1) by ring, pow_add]
        calc Real.exp v * ((1 / 2 : ℝ) ^ K * (1 / 2) ^ (j + 1))
            = (Real.exp v * (1 / 2 : ℝ) ^ K) * (1 / 2) ^ (j + 1) := by ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ (j + 1) := mul_le_mul_of_nonneg_right hev (by positivity)
          _ = (1 / 2 : ℝ) ^ (j + 1) := one_mul _
  obtain ⟨hasum, hatsum⟩ := F2J.asum K
  have step4 : ∑' j, ENNReal.ofReal (a j) = ENNReal.ofReal (2 * K + 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hasum]
    exact congrArg ENNReal.ofReal hatsum
  have hKle : (K : ℝ) ≤ 2 * v + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hfin : (K : ℝ) ^ 2 + (2 * K + 3) ≤ (4 * (L + 1) ^ 2 + 2) * (1 + u) ^ 2 := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hA : (K : ℝ) ^ 2 + (2 * K + 3) ≤ (2 * v + 2) ^ 2 + 2 := by nlinarith
    have hB : 2 * v + 2 ≤ 2 * (L + 1) * (1 + u) := by rw [hv]; nlinarith
    have hC : (2 * v + 2) ^ 2 ≤ (2 * (L + 1) * (1 + u)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB 2
    have hD : (2 : ℝ) ≤ 2 * (1 + u) ^ 2 := by nlinarith
    nlinarith
  calc ∫⁻ ω, ((Ncnt ω : ℕ) : ℝ≥0∞) ^ 2
      ≤ (K : ℝ≥0∞) ^ 2 + ∑' j, c j * ℙ {ω | Ssum (K + j + 1) ω ≤ v} := step1.trans step2.le
    _ ≤ (K : ℝ≥0∞) ^ 2 + ∑' j, ENNReal.ofReal (a j) :=
        add_le_add_right (ENNReal.tsum_le_tsum step3) _
    _ = ENNReal.ofReal ((K : ℝ) ^ 2 + (2 * K + 3)) := by
        rw [step4, ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)
          (by positivity : (0 : ℝ) ≤ 2 * K + 3),
          ENNReal.ofReal_pow (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((4 * (L + 1) ^ 2 + 2) * (1 + u) ^ 2) := ENNReal.ofReal_le_ofReal hfin

end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace ProcessingNetworks.MArP.E7

namespace F6

lemma rate_pos {I d r : ℕ} (D : MArPData I d r) : ∀ s, 0 < exitRate D.Λ s :=
  fun s => D.generator.exit_pos s

lemma jumpTime_succ {S Ω : Type*} (rate : S → ℝ) (Y : ℕ → Ω → S) (c : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ProcessingNetworks.Stability.jumpTime rate Y c (n + 1) ω =
      ProcessingNetworks.Stability.jumpTime rate Y c n ω + c n ω / rate (Y n ω) := rfl

lemma jumpTime_mono {S Ω : Type*} (rate : S → ℝ) (Y : ℕ → Ω → S) (c : ℕ → Ω → ℝ) (ω : Ω)
    (hrate : ∀ s, 0 < rate s) (hpos : ∀ n, 0 < c n ω) :
    Monotone (fun n => ProcessingNetworks.Stability.jumpTime rate Y c n ω) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [jumpTime_succ]
  have := div_pos (hpos n) (hrate (Y n ω))
  linarith

lemma jumpTime_meas {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    (P : MArPPrimitives D Ω) (n : ℕ) :
    Measurable (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 := P.armc.clock_measurable n
    have h2 : Measurable (fun ω => exitRate D.Λ (P.embedded n ω)) :=
      (measurable_of_countable (fun s : Fin d => exitRate D.Λ s)).comp
        (P.armc.jump_chain.measurable n)
    have e : ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock (n + 1) =
        fun ω => ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock n ω +
          P.clock n ω / exitRate D.Λ (P.embedded n ω) := by
      funext ω; rfl
    rw [e]
    exact ih.add (h1.div h2)

lemma good_ae {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) :
    ∀ᵐ ω, (∀ n, 0 < P.clock n ω) ∧
      (∀ (n : ℕ) (t : ℝ),
        ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock n ω ≤ t →
          t < ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock (n + 1) ω →
            P.Y t ω = P.embedded n ω) ∧
      Tendsto (fun n => ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock n ω)
        atTop atTop := by
  filter_upwards [clock_pos P.armc, P.armc.sample_path, nonexp_finite P.armc] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma occ_bounds {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    (P : MArPPrimitives D Ω) (ω : Ω) (hg1 : ∀ n, 0 < P.clock n ω)
    (hg2 : ∀ (n : ℕ) (t : ℝ),
        ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock n ω ≤ t →
          t < ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock (n + 1) ω →
            P.Y t ω = P.embedded n ω)
    (hg3 : Tendsto (fun n => ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded
      P.clock n ω) atTop atTop) (s : Fin d) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ occupationTime P.Y s u ω ∧ occupationTime P.Y s u ω ≤ u := by
  obtain ⟨K, hK⟩ := (tendsto_atTop.1 hg3 u).exists
  rw [occ_formula (rate_pos D) P.embedded P.clock P.Y ω hg1 hg2 s K u hu hK]
  have hmono := jumpTime_mono (exitRate D.Λ) P.embedded P.clock ω (rate_pos D) hg1
  have hd : ∀ k, 0 ≤ min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded
      P.clock (k + 1) ω) u - min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ)
        P.embedded P.clock k ω) u :=
    fun k => sub_nonneg.2 (min_le_min_right _ (hmono (Nat.le_succ k)))
  constructor
  · exact Finset.sum_nonneg fun k _ => by split_ifs; exacts [hd k, le_rfl]
  · calc _ ≤ ∑ k ∈ Finset.range K,
          (min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock (k + 1) ω) u
            - min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock k ω) u) :=
          Finset.sum_le_sum fun k _ => by split_ifs; exacts [le_rfl, hd k]
      _ = min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock K ω) u -
            min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock 0 ω) u :=
          Finset.sum_range_sub (fun k => min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ)
            P.embedded P.clock k ω) u) K
      _ = u := by
          rw [min_eq_right hK]
          have h0 : ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock 0 ω = 0 :=
            rfl
          rw [h0, min_eq_left hu]
          ring

lemma trig_le {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    (P : MArPPrimitives D Ω) (k : Fin r) (s s' : Fin d) (u : ℝ) (ω : Ω) :
    triggeredCount P k s s' u ω ≤ jumpCount P.embedded
      (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω := by
  unfold triggeredCount
  calc _ ≤ ∑ n ∈ Finset.range (jumpCount P.embedded
        (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω), 1 :=
        Finset.sum_le_sum fun n _ => by split_ifs <;> simp
    _ = _ := by simp

lemma xi_rand {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ → Ω → ℕ) (hmeas : ∀ t, Measurable (Z t))
    (hrc : ∀ ω t, 0 ≤ t → ContinuousWithinAt (fun t => (Z t ω : ℝ)) (Set.Ici t) t)
    (R : Ω → ℝ) (hR : Measurable R) (hR0 : ∀ ω, 0 ≤ R ω) :
    Measurable (fun ω => (Z (R ω) ω : ℝ)) := by
  have hmeas_m : ∀ m : ℕ, Measurable (fun ω => (Z ((⌈R ω * 2 ^ m⌉₊ : ℝ) / 2 ^ m) ω : ℝ)) := by
    intro m
    have hn : Measurable (fun ω => ⌈R ω * 2 ^ m⌉₊) := (hR.mul_const _).nat_ceil
    have hF : Measurable (fun p : ℕ × Ω => (Z ((p.1 : ℝ) / 2 ^ m) p.2 : ℝ)) :=
      measurable_from_prod_countable_right
        (fun n => (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hmeas ((n : ℝ) / 2 ^ m)))
    have := hF.comp (f := fun ω => (⌈R ω * 2 ^ m⌉₊, ω)) (hn.prodMk measurable_id)
    exact this
  refine measurable_of_tendsto_metrizable hmeas_m (tendsto_pi_nhds.2 fun ω => ?_)
  have hpow : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
  have hlo : ∀ m : ℕ, R ω ≤ (⌈R ω * 2 ^ m⌉₊ : ℝ) / 2 ^ m := fun m => by
    rw [le_div_iff₀ (hpow m)]; exact Nat.le_ceil _
  have hhi : ∀ m : ℕ, (⌈R ω * 2 ^ m⌉₊ : ℝ) / 2 ^ m ≤ R ω + (1 / 2) ^ m := fun m => by
    have e : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [div_le_iff₀ (hpow m), add_mul, e]
    exact (Nat.ceil_lt_add_one (mul_nonneg (hR0 ω) (hpow m).le)).le
  have hlim : Tendsto (fun m : ℕ => (⌈R ω * 2 ^ m⌉₊ : ℝ) / 2 ^ m) atTop (𝓝[≥] (R ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlo⟩
    have h2 : Tendsto (fun m : ℕ => R ω + (1 / 2 : ℝ) ^ m) atTop (𝓝 (R ω)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hlo hhi
  exact (hrc ω (R ω) (hR0 ω)).tendsto.comp hlim

lemma occ_aemeas {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (s : Fin d) (u : ℝ)
    (hu : 0 ≤ u) : AEMeasurable (fun ω => occupationTime P.Y s u ω) ℙ := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun K ω => ∑ k ∈ Finset.range K,
    if P.embedded k ω = s then
      (min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock (k + 1) ω) u -
        min (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock k ω) u)
    else 0) (fun K => ?_) ?_
  · refine Measurable.aemeasurable (Finset.measurable_fun_sum _ fun k _ => ?_)
    refine Measurable.ite ?_ (((jumpTime_meas P (k + 1)).min measurable_const).sub
      ((jumpTime_meas P k).min measurable_const)) measurable_const
    exact (P.armc.jump_chain.measurable k) (measurableSet_singleton s)
  · filter_upwards [good_ae P] with ω hg
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_atTop.1 hg.2.2 u] with K hK
    exact occ_formula (rate_pos D) P.embedded P.clock P.Y ω hg.1 hg.2.1 s K u hu hK

lemma jc_aemeas {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (s s' : Fin d) (u : ℝ) :
    AEMeasurable (fun ω => (jumpCount P.embedded
      (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω : ℝ)) ℙ := by
  by_cases hss : s = s'
  · have e : (fun ω => (jumpCount P.embedded
        (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω : ℝ)) =
        fun _ => 0 := by
      funext ω; simp [jumpCount, hss]
    rw [e]; exact aemeasurable_const
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun K ω => ∑ k ∈ Finset.range K,
    if ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock (k + 1) ω ≤ u ∧
      P.embedded k ω = s ∧ P.embedded (k + 1) ω = s' then (1 : ℝ) else 0) (fun K => ?_) ?_
  · refine Measurable.aemeasurable (Finset.measurable_fun_sum _ fun k _ => ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (jumpTime_meas P (k + 1)) measurable_const).inter
      (((P.armc.jump_chain.measurable k) (measurableSet_singleton s)).inter
        ((P.armc.jump_chain.measurable (k + 1)) (measurableSet_singleton s')))
  · filter_upwards [good_ae P] with ω hg
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_atTop.1 hg.2.2 (u + 1)] with K hK
    rw [jc_formula (rate_pos D) P.embedded P.clock ω hg.1 s s' hss K u (by linarith),
      Finset.card_filter]
    push_cast
    rfl

lemma trig_aemeas {I d r : ℕ} {D : MArPData I d r} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (k : Fin r) (s s' : Fin d)
    (u : ℝ) : AEMeasurable (fun ω => (triggeredCount P k s s' u ω : ℝ)) ℙ := by
  obtain ⟨JR, hJR, hJe⟩ := jc_aemeas P s s' u
  have hF : Measurable (fun p : ℕ × Ω => ∑ n ∈ Finset.range p.1,
      if P.ζ n s s' p.2 = k.succ then (1 : ℝ) else 0) :=
    measurable_from_prod_countable_right (fun m => by
      show Measurable (fun ω : Ω => ∑ n ∈ Finset.range m,
        if P.ζ n s s' ω = k.succ then (1 : ℝ) else 0)
      refine Finset.measurable_fun_sum _ fun n _ => ?_
      exact Measurable.ite ((P.ζ_measurable n s s') (measurableSet_singleton k.succ))
        measurable_const measurable_const)
  refine (hF.comp (hJR.nat_floor.prodMk measurable_id)).aemeasurable.congr ?_
  filter_upwards [hJe] with ω hω
  simp only [Function.comp_apply]
  rw [← hω, Nat.floor_natCast]
  unfold triggeredCount
  push_cast
  rfl

end F6

theorem arrival_aemeas {I d r : ℕ} (D : MArPData I d r) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (u : ℝ) (hu : 0 ≤ u)
    (i : Fin I) : AEMeasurable (fun ω => (arrivalProcess P u ω i : ℝ)) ℙ := by
  have hxi : ∀ k s, AEMeasurable (fun ω => (P.ξ k (D.β k s * occupationTime P.Y s u ω) ω : ℝ)) ℙ := by
    intro k s
    obtain ⟨Tm, hTm, hTe⟩ := F6.occ_aemeas P s u hu
    refine (F6.xi_rand (P.ξ k) (P.ξ_measurable k) (fun ω t ht => (P.ξ_poisson k).2.2.2.1 ω t ht)
      (fun ω => D.β k s * max (Tm ω) 0) (measurable_const.mul (hTm.max measurable_const))
      (fun ω => mul_nonneg (D.β_nonneg k s) (le_max_right _ _))).aemeasurable.congr ?_
    filter_upwards [hTe, F6.good_ae P] with ω h1 hg
    have h2 := (F6.occ_bounds P ω hg.1 hg.2.1 hg.2.2 s u hu).1
    rw [← h1, max_eq_left h2]
  have heq : (fun ω => (arrivalProcess P u ω i : ℝ)) = fun ω => ∑ k, (D.δ k i : ℝ) *
      (∑ s, (P.ξ k (D.β k s * occupationTime P.Y s u ω) ω : ℝ) +
        ∑ s, ∑ s', (triggeredCount P k s s' u ω : ℝ)) := by
    funext ω
    simp only [arrivalProcess, batchCount]
    push_cast
    rfl
  rw [heq]
  exact Finset.aemeasurable_fun_sum _ fun k _ =>
    ((Finset.aemeasurable_fun_sum _ fun s _ => hxi k s).add
      (Finset.aemeasurable_fun_sum _ fun s _ => Finset.aemeasurable_fun_sum _ fun s' _ =>
        F6.trig_aemeas P k s s' u)).const_mul _

theorem arrival_bound {I d r : ℕ} (D : MArPData I d r) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) :
    ∀ᵐ ω, ∀ u : ℝ, 0 ≤ u → ∀ i : Fin I,
      (arrivalProcess P u ω i : ℝ) ≤ ∑ k, (D.δ k i : ℝ) *
        (∑ s, (P.ξ k (D.β k s * u) ω : ℝ) +
          ∑ s, ∑ s', (jumpCount P.embedded
            (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock)
              s s' u ω : ℝ)) := by
  filter_upwards [F6.good_ae P] with ω hg
  intro u hu i
  simp only [arrivalProcess, batchCount]
  push_cast
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · refine Finset.sum_le_sum fun s _ => ?_
    have hT := F6.occ_bounds P ω hg.1 hg.2.1 hg.2.2 s u hu
    exact (P.ξ_poisson k).2.2.1 ω (Set.mem_Ici.2 (mul_nonneg (D.β_nonneg k s) hT.1))
      (Set.mem_Ici.2 (mul_nonneg (D.β_nonneg k s) hu))
      (mul_le_mul_of_nonneg_left hT.2 (D.β_nonneg k s))
  · exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => by
      exact_mod_cast F6.trig_le P k s s' u ω

end ProcessingNetworks.MArP.E7

end

section
open Filter Topology

namespace ProcessingNetworks.MArP.E7
namespace Glue

theorem tendsto_nonneg_lim {g : ℝ → ℝ} {a : ℝ} (hg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (h : Tendsto (fun t => (1 / t) * g t) atTop (𝓝 a)) : 0 ≤ a := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mul_nonneg (by positivity) (hg t ht)

theorem comp_ratio {f g : ℝ → ℝ} {a L : ℝ} (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hfm : MonotoneOn f (Set.Ici 0))
    (hf : Tendsto (fun u => f u / u) atTop (𝓝 L)) (hg0 : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hg : Tendsto (fun t => (1 / t) * g t) atTop (𝓝 a)) :
    Tendsto (fun t => (1 / t) * f (g t)) atTop (𝓝 (L * a)) := by
  have ha : 0 ≤ a := tendsto_nonneg_lim hg0 hg
  rcases ha.lt_or_eq with ha | ha
  · 
    have hgt : Tendsto g atTop atTop := by
      have h2 : ∀ᶠ t in atTop, a / 2 < (1 / t) * g t :=
        hg.eventually (lt_mem_nhds (by linarith))
      refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop (by linarith : 0 < a / 2)))
      filter_upwards [h2, eventually_gt_atTop (0 : ℝ)] with t ht htp
      have : a / 2 * t < g t := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ htp] at ht; linarith
      simp only [id]; linarith
    have h1 := (hf.comp hgt).mul hg
    refine h1.congr' ?_
    filter_upwards [hgt.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with t ht htp
    simp only [Function.comp]
    field_simp
  · subst ha
    simp only [mul_zero]

    have hev : ∀ᶠ u in atTop, f u / u < L + 1 := hf.eventually (gt_mem_nhds (by linarith))
    obtain ⟨U, hU⟩ := eventually_atTop.1 (hev.and (eventually_gt_atTop (0 : ℝ)))
    have hU0 : 0 < max U 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hbound : ∀ u, 0 ≤ u → f u ≤ f (max U 1) + |L + 1| * u := by
      intro u hu
      by_cases huU : u ≤ max U 1
      · have := hfm (Set.mem_Ici.2 hu) (Set.mem_Ici.2 hU0.le) huU
        nlinarith [abs_nonneg (L + 1)]
      · push Not at huU
        have hUu : U ≤ u := le_trans (le_max_left _ _) huU.le
        obtain ⟨h1, h2⟩ := hU u hUu
        rw [div_lt_iff₀ h2] at h1
        have := le_abs_self (L + 1)
        nlinarith [hf0 (max U 1) hU0.le]
    have hup : Tendsto (fun t => (1 / t) * (f (max U 1) + |L + 1| * g t)) atTop (𝓝 0) := by
      have e1 : Tendsto (fun t : ℝ => (1 / t) * f (max U 1)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.mul_const (f (max U 1)))
      have e2 := hg.const_mul (|L + 1|)
      simp only [mul_zero] at e2
      have := e1.add e2
      simp only [add_zero] at this
      refine this.congr' ?_
      filter_upwards with t
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (by positivity) (hf0 _ (hg0 t ht))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_le_mul_of_nonneg_left (hbound _ (hg0 t ht)) (by positivity)

theorem comp_count {F : ℕ → ℝ} {J : ℝ → ℕ} {q a : ℝ} (hF0 : ∀ m, 0 ≤ F m)
    (hFm : ∀ m, F m ≤ m)
    (hF : Tendsto (fun m : ℕ => (1 / (m : ℝ)) * F m) atTop (𝓝 q))
    (hJ : Tendsto (fun t => (1 / t) * (J t : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun t => (1 / t) * F (J t)) atTop (𝓝 (q * a)) := by
  have ha : 0 ≤ a := tendsto_nonneg_lim (fun t _ => Nat.cast_nonneg (J t)) hJ
  rcases ha.lt_or_eq with ha | ha
  · have hJt : Tendsto J atTop atTop := by
      have h2 : ∀ᶠ t in atTop, a / 2 < (1 / t) * (J t : ℝ) :=
        hJ.eventually (lt_mem_nhds (by linarith))
      have hR : Tendsto (fun t => (J t : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop (by linarith : 0 < a / 2)))
        filter_upwards [h2, eventually_gt_atTop (0 : ℝ)] with t ht htp
        have : a / 2 * t < J t := by
          rw [one_div, inv_mul_eq_div, lt_div_iff₀ htp] at ht; linarith
        simp only [id]; linarith
      exact tendsto_natCast_atTop_iff.1 hR
    have h1 := (hF.comp hJt).mul hJ
    refine h1.congr' ?_
    filter_upwards [hJt.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with t ht htp
    have : (0 : ℝ) < J t := by exact_mod_cast ht
    simp only [Function.comp]
    field_simp
  · subst ha
    simp only [mul_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJ ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (by positivity) (hF0 _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_le_mul_of_nonneg_left (hFm _) (by positivity)

theorem scale_time {φ : ℝ → ℝ} {L h : ℝ} (hh : 0 < h)
    (hφ : Tendsto (fun u => (1 / u) * φ u) atTop (𝓝 L)) :
    Tendsto (fun t => (1 / t) * φ (h * t)) atTop (𝓝 (L * h)) := by
  have hc : Tendsto (fun t : ℝ => h * t) atTop atTop := tendsto_id.const_mul_atTop hh
  have := (hφ.comp hc).mul_const h
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp]
  field_simp

end Glue
end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology

namespace ProcessingNetworks.MArP.E7
namespace Glue

theorem zeta_slln {I d r : ℕ} (D : MArPData I d r) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) :
    ∀ᵐ ω, ∀ (s s' : Fin d) (k : Fin r), Tendsto (fun m : ℕ => (1 / (m : ℝ)) *
      ∑ n ∈ Finset.range m, if P.ζ n s s' ω = k.succ then (1 : ℝ) else 0) atTop
        (𝓝 (D.q k s s')) := by
  classical
  rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro s'; rw [ae_all_iff]; intro k
  set g : Fin (r + 1) → ℝ := fun j => if j = k.succ then 1 else 0 with hg
  have hgm : Measurable g := measurable_of_finite g

  have hind : iIndepFun (fun n : ℕ => P.ζ n s s') ℙ := by
    have h1 := P.independent.precomp (g := fun n : ℕ => Sum.inr (Sum.inr (n, s, s')))
      (fun a b hab => by simpa using hab)
    rw [iIndepFun_iff_iIndep]
    exact h1
  have hind2 : iIndepFun (fun n : ℕ => g ∘ P.ζ n s s') ℙ := hind.comp (fun _ => g) (fun _ => hgm)

  have hlaw : ∀ n, Measure.map (P.ζ n s s') ℙ = Measure.map (P.ζ 0 s s') ℙ := by
    intro n
    ext A hA
    rw [Measure.map_apply (P.ζ_measurable n s s') hA, Measure.map_apply (P.ζ_measurable 0 s s') hA]
    have hsplit : ∀ m, ℙ (P.ζ m s s' ⁻¹' A) = ∑ j ∈ (Finset.univ.filter (· ∈ A)), ℙ {ω | P.ζ m s s' ω = j} := by
      intro m
      have : P.ζ m s s' ⁻¹' A = ⋃ j ∈ (Finset.univ.filter (· ∈ A)), {ω | P.ζ m s s' ω = j} := by
        ext ω; simp
      rw [this, measure_biUnion_finset]
      · intro i _ j _ hij
        exact Set.disjoint_left.2 (fun ω h1 h2 => hij (h1.symm.trans h2))
      · intro j _; exact P.ζ_measurable m s s' (measurableSet_singleton j)
    rw [hsplit n, hsplit 0]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases Fin.eq_zero_or_eq_succ j with hj | ⟨k', hk'⟩
    · subst hj; rw [P.ζ_law_none, P.ζ_law_none]
    · subst hk'; rw [P.ζ_law_batch, P.ζ_law_batch]
  have hident : ∀ n, IdentDistrib (g ∘ P.ζ n s s') (g ∘ P.ζ 0 s s') ℙ ℙ := by
    intro n
    exact (IdentDistrib.mk (P.ζ_measurable n s s').aemeasurable
      (P.ζ_measurable 0 s s').aemeasurable (hlaw n)).comp hgm
  have hint : Integrable (g ∘ P.ζ 0 s s') ℙ := by
    refine Integrable.of_bound (C := 1) (hgm.comp (P.ζ_measurable 0 s s')).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Function.comp, hg]; split_ifs <;> simp
  have hmean : ∫ ω, (g ∘ P.ζ 0 s s') ω = D.q k s s' := by
    have : (g ∘ P.ζ 0 s s') = Set.indicator (P.ζ 0 s s' ⁻¹' {k.succ}) (fun _ => (1 : ℝ)) := by
      funext ω; simp [hg, Set.indicator]
    rw [this, integral_indicator ((P.ζ_measurable 0 s s') (measurableSet_singleton _)),
      setIntegral_const, measureReal_def, smul_eq_mul, mul_one]
    rw [show P.ζ 0 s s' ⁻¹' {k.succ} = {ω | P.ζ 0 s s' ω = k.succ} from rfl, P.ζ_law_batch, ENNReal.toReal_ofReal (D.q_nonneg k s s')]
  have hslln := strong_law_ae_real (fun n => g ∘ P.ζ n s s') hint
    (fun i j hij => hind2.indepFun hij) hident
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  refine hω.congr (fun m => ?_)
  simp only [Function.comp, hg]
  ring

end Glue
end ProcessingNetworks.MArP.E7

end

section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ProcessingNetworks.MArP.E7
namespace Glue

theorem ui_of_L2 {ι Ω : Type*} [MeasureSpace Ω] (X : ι → Ω → ℝ)
    (hm : ∀ i, AEMeasurable (X i) ℙ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hb : ∀ i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ≤ C) : IsUniformlyIntegrable X := by
  refine ⟨hm, ?_⟩
  have key : ∀ a : ℝ, 0 < a → ∀ i,
      ∫⁻ ω, Set.indicator {ω | a < |X i ω|} (fun ω => ‖X i ω‖ₑ) ω ≤ C * (ENNReal.ofReal a)⁻¹ := by
    intro a ha i
    have hane : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simpa using ha)
    calc ∫⁻ ω, Set.indicator {ω | a < |X i ω|} (fun ω => ‖X i ω‖ₑ) ω
        ≤ ∫⁻ ω, ‖X i ω‖ₑ ^ 2 * (ENNReal.ofReal a)⁻¹ := by
          refine lintegral_mono (fun ω => ?_)
          by_cases hω : a < |X i ω|
          · rw [Set.indicator_of_mem (by exact hω)]
            rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
              ← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [sq, mul_assoc]
            have : 1 ≤ |X i ω| * a⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ ha]; linarith
            nlinarith [abs_nonneg (X i ω)]
          · rw [Set.indicator_of_notMem (by exact hω)]; exact bot_le
      _ = (∫⁻ ω, ‖X i ω‖ₑ ^ 2) * (ENNReal.ofReal a)⁻¹ := lintegral_mul_const' _ _ hane
      _ ≤ C * (ENNReal.ofReal a)⁻¹ := by gcongr; exact hb i
  have hlim : Tendsto (fun a : ℝ => C * (ENNReal.ofReal a)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => (ENNReal.ofReal a)⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_iff.2 ENNReal.tendsto_ofReal_atTop
      simpa using this
    have := ENNReal.Tendsto.const_mul h1 (Or.inr hC)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact iSup_le (key a ha)

end Glue
end ProcessingNetworks.MArP.E7

end


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ProcessingNetworks.MArP.E7
namespace Glue

theorem occ_nonneg {S Ω : Type*} (X : ℝ → Ω → S) (s : S) (t : ℝ) (ht : 0 ≤ t) (ω : Ω) :
    0 ≤ occupationTime X s t ω := by
  unfold occupationTime
  refine intervalIntegral.integral_nonneg ht (fun u _ => ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem rate_limit {I d r : ℕ} (D : MArPData I d r) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (π : PMF (Fin d))
    (hπ : ProcessingNetworks.Stability.IsStationaryDistribution
      (jumpMatrix D.generator) (exitRate D.Λ) π) :
    ∀ᵐ ω, ∀ i, Tendsto (fun u : ℝ => (1 / u) * (arrivalProcess P u ω i : ℝ)) atTop
      (𝓝 (arrivalRate D π i)) := by
  have hC := ctmc_slln_finite D.generator D.p P.armc D.irreducible π hπ
  have hZ := zeta_slln D P
  have hξ : ∀ᵐ ω, ∀ k : Fin r, Tendsto (fun u : ℝ => (P.ξ k u ω : ℝ) / u) atTop (𝓝 1) := by
    rw [ae_all_iff]; intro k
    have := poisson_slln 1 (fun ω t => (P.ξ k t ω : ℝ)) (P.ξ_poisson k)
    simpa using this
  filter_upwards [hC, hZ, hξ] with ω hCω hZω hξω
  intro i
  have hterm1 : ∀ k s, Tendsto (fun u : ℝ => (1 / u) *
      (P.ξ k (D.β k s * occupationTime P.Y s u ω) ω : ℝ)) atTop
        (𝓝 ((π s).toReal * D.β k s)) := by
    intro k s
    have h := comp_ratio (f := fun v => (P.ξ k v ω : ℝ))
      (g := fun u => D.β k s * occupationTime P.Y s u ω) (a := D.β k s * (π s).toReal) (L := 1)
      (fun _ _ => Nat.cast_nonneg _) ((P.ξ_poisson k).2.2.1 ω) (hξω k)
      (fun t ht => mul_nonneg (D.β_nonneg k s) (occ_nonneg _ _ _ ht _))
      (by
        have := (hCω.1 s).const_mul (D.β k s)
        refine this.congr (fun t => ?_)
        ring)
    rw [one_mul, mul_comm] at h
    exact h
  have hterm2 : ∀ k s s', Tendsto (fun u : ℝ => (1 / u) *
      (triggeredCount P k s s' u ω : ℝ)) atTop
        (𝓝 ((π s).toReal * D.Λ s s' * D.q k s s')) := by
    intro k s s'
    by_cases hss : s = s'
    · subst hss
      rw [D.q_diag, mul_zero]
      have : ∀ u, triggeredCount P k s s u ω = 0 := by
        intro u; simp [triggeredCount, jumpCount]
      simp [this]
    · have h := comp_count
        (F := fun m => ∑ n ∈ Finset.range m, if P.ζ n s s' ω = k.succ then (1 : ℝ) else 0)
        (J := fun u => jumpCount P.embedded
          (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω)
        (fun m => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        (fun m => by
          calc (∑ n ∈ Finset.range m, if P.ζ n s s' ω = k.succ then (1 : ℝ) else 0)
              ≤ ∑ n ∈ Finset.range m, (1 : ℝ) :=
                Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
            _ = m := by simp)
        (hZω s s' k) (hCω.2 s s' hss)
      have e : ∀ u, (triggeredCount P k s s' u ω : ℝ) =
          ∑ n ∈ Finset.range (jumpCount P.embedded
            (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω),
            if P.ζ n s s' ω = k.succ then (1 : ℝ) else 0 := by
        intro u; simp [triggeredCount]
      simp only [e]
      convert h using 2
      ring
  have hbatch : ∀ k, Tendsto (fun u : ℝ => (1 / u) * (batchCount P k u ω : ℝ)) atTop
      (𝓝 (batchRate D π k)) := by
    intro k
    have h1 := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun s _ => hterm1 k s)
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun s _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun s' _ => hterm2 k s s'))
    have := h1.add h2
    refine this.congr (fun u => ?_)
    simp only [batchCount, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin r)) (fun k _ =>
    (hbatch k).const_mul (D.δ k i : ℝ))
  unfold arrivalRate
  refine h.congr (fun u => ?_)
  simp only [arrivalProcess, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem sq_bound_aux {r d : ℕ} (y : Fin r → Fin d → ℝ) (z X : ℝ) (hy : ∀ k s, 0 ≤ y k s)
    (_hz : 0 ≤ z) (hX0 : 0 ≤ X) (hX : X ≤ ∑ k, ∑ s, y k s + z) :
    X ^ 2 ≤ ∑ k, ∑ s, (2 * r * d) * y k s ^ 2 + 2 * z ^ 2 := by
  have hY0 : 0 ≤ ∑ k, ∑ s, y k s := Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun s _ => hy k s))
  have h1 : X ^ 2 ≤ 2 * (∑ k, ∑ s, y k s) ^ 2 + 2 * z ^ 2 := by
    have : X ^ 2 ≤ (∑ k, ∑ s, y k s + z) ^ 2 := pow_le_pow_left₀ hX0 hX 2
    nlinarith [sq_nonneg ((∑ k, ∑ s, y k s) - z)]
  have h2 : (∑ k, ∑ s, y k s) ^ 2 ≤ (r : ℝ) * ∑ k, (∑ s, y k s) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun k => ∑ s, y k s)
    simpa using this
  have h3 : ∀ k, (∑ s, y k s) ^ 2 ≤ (d : ℝ) * ∑ s, y k s ^ 2 := by
    intro k
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun s => y k s)
    simpa using this
  have h4 : (r : ℝ) * ∑ k, (∑ s, y k s) ^ 2 ≤ (r : ℝ) * ∑ k, (d : ℝ) * ∑ s, y k s ^ 2 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => h3 k)) (Nat.cast_nonneg r)
  have e : ∑ k, ∑ s, (2 * r * d) * y k s ^ 2 = 2 * ((r : ℝ) * ∑ k, (d : ℝ) * ∑ s, y k s ^ 2) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun s _ => ?_)); ring
  rw [e]; linarith

theorem ui_part {I d r : ℕ} (D : MArPData I d r) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (h : ℝ) (hh : 0 ≤ h) :
    IsUniformlyIntegrable
      (fun (t : Set.Ici (1 : ℝ)) ω =>
        (1 / (t : ℝ)) * ∑ i, (arrivalProcess P ((t : ℝ) * h) ω i : ℝ)) := by
  obtain ⟨C, hC⟩ := jumps_sq P.armc
  set C' := max C 0 with hC'
  set a : Fin r → ℝ := fun k => ∑ i, (D.δ k i : ℝ) with ha
  set A : ℝ := ∑ k, a k with hA
  have ha0 : ∀ k, 0 ≤ a k := fun k => Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun k _ => ha0 k)
  set K : ℝ := ∑ k, ∑ s, (2 * r * d) * (a k) ^ 2 * ((D.β k s * h) ^ 2 + D.β k s * h) +
    2 * A ^ 2 * (C' * (1 + h) ^ 2) with hK
  refine ui_of_L2 _ (fun t => ?_) (ENNReal.ofReal K) ENNReal.ofReal_ne_top (fun t => ?_)
  · have ht : 0 ≤ (t : ℝ) * h := mul_nonneg (le_trans zero_le_one t.2) hh
    exact (Finset.aemeasurable_fun_sum _ (fun i _ => arrival_aemeas D P _ ht i)).const_mul _
  · obtain ⟨t, ht1⟩ := t
    simp only
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht1
    set u := t * h with hu
    have hu0 : 0 ≤ u := mul_nonneg ht0.le hh
    set Jt : Ω → ℕ := fun ω => ∑ s, ∑ s', jumpCount P.embedded
      (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω with hJt

    have hpt : ∀ᵐ ω, ‖(1 / t) * ∑ i, (arrivalProcess P u ω i : ℝ)‖ₑ ^ 2 ≤
        ∑ k, ∑ s, ENNReal.ofReal ((2 * r * d) * (a k / t) ^ 2) *
          ENNReal.ofReal (P.ξ k (D.β k s * u) ω : ℝ) ^ 2 +
        ENNReal.ofReal (2 * (A / t) ^ 2) * ((Jt ω : ℕ) : ℝ≥0∞) ^ 2 := by
      filter_upwards [arrival_bound D P] with ω hb
      set X := (1 / t) * ∑ i, (arrivalProcess P u ω i : ℝ) with hX
      have hX0 : 0 ≤ X := mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _))
      have hJ : (∑ s, ∑ s', (jumpCount P.embedded
          (ProcessingNetworks.Stability.jumpTime (exitRate D.Λ) P.embedded P.clock) s s' u ω : ℝ))
          = (Jt ω : ℝ) := by simp [hJt]
      have hXle : X ≤ ∑ k, ∑ s, (a k / t) * (P.ξ k (D.β k s * u) ω : ℝ) + (A / t) * (Jt ω : ℝ) := by
        have h1 : ∑ i, (arrivalProcess P u ω i : ℝ) ≤ ∑ i, ∑ k, (D.δ k i : ℝ) *
            (∑ s, (P.ξ k (D.β k s * u) ω : ℝ) + (Jt ω : ℝ)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have := hb u hu0 i
          rw [hJ] at this
          exact this
        have e : ∑ i, ∑ k, (D.δ k i : ℝ) * (∑ s, (P.ξ k (D.β k s * u) ω : ℝ) + (Jt ω : ℝ)) =
            ∑ k, ∑ s, a k * (P.ξ k (D.β k s * u) ω : ℝ) + A * (Jt ω : ℝ) := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hA, ha, Finset.sum_mul]
        rw [e] at h1
        calc X ≤ (1 / t) * (∑ k, ∑ s, a k * (P.ξ k (D.β k s * u) ω : ℝ) + A * (Jt ω : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by
              simp only [mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun s _ => ?_))
                ring
              · ring
      have hsq := sq_bound_aux (r := r) (d := d) (fun k s => (a k / t) * (P.ξ k (D.β k s * u) ω : ℝ))
        ((A / t) * (Jt ω : ℝ)) X
        (fun k s => mul_nonneg (div_nonneg (ha0 k) ht0.le) (Nat.cast_nonneg _))
        (mul_nonneg (div_nonneg hA0 ht0.le) (Nat.cast_nonneg _)) hX0 hXle
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hX0, ← ENNReal.ofReal_pow hX0]
      calc ENNReal.ofReal (X ^ 2)
          ≤ ENNReal.ofReal (∑ k, ∑ s, (2 * r * d) * ((a k / t) * (P.ξ k (D.β k s * u) ω : ℝ)) ^ 2 +
              2 * ((A / t) * (Jt ω : ℝ)) ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ = ∑ k, ∑ s, ENNReal.ofReal ((2 * r * d) * (a k / t) ^ 2) *
              ENNReal.ofReal (P.ξ k (D.β k s * u) ω : ℝ) ^ 2 +
            ENNReal.ofReal (2 * (A / t) ^ 2) * ((Jt ω : ℕ) : ℝ≥0∞) ^ 2 := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
            (fun s _ => by positivity))) (by positivity)]
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg (fun s _ => by positivity))]
          congr 1
          · refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by positivity)]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring

    have hmeasξ : ∀ k s, Measurable (fun ω => ENNReal.ofReal ((P.ξ k (D.β k s * u) ω : ℕ) : ℝ) ^ 2) := by
      intro k s
      exact ((measurable_from_top.comp (P.ξ_measurable k _)).ennreal_ofReal).pow_const 2
    calc ∫⁻ ω, ‖(1 / t) * ∑ i, (arrivalProcess P u ω i : ℝ)‖ₑ ^ 2
        ≤ ∫⁻ ω, (∑ k, ∑ s, ENNReal.ofReal ((2 * r * d) * (a k / t) ^ 2) *
          ENNReal.ofReal (P.ξ k (D.β k s * u) ω : ℝ) ^ 2 +
          ENNReal.ofReal (2 * (A / t) ^ 2) * ((Jt ω : ℕ) : ℝ≥0∞) ^ 2) := lintegral_mono_ae hpt
      _ = ∑ k, ∑ s, ENNReal.ofReal ((2 * r * d) * (a k / t) ^ 2) *
            (∫⁻ ω, ENNReal.ofReal (P.ξ k (D.β k s * u) ω : ℝ) ^ 2) +
          ENNReal.ofReal (2 * (A / t) ^ 2) * (∫⁻ ω, ((Jt ω : ℕ) : ℝ≥0∞) ^ 2) := by
        rw [lintegral_add_left' (Finset.aemeasurable_fun_sum _ (fun k _ => Finset.aemeasurable_fun_sum _
          (fun s _ => ((hmeasξ k s).const_mul _).aemeasurable)))]
        rw [lintegral_finsetSum' _ (fun k _ => Finset.aemeasurable_fun_sum _
          (fun s _ => ((hmeasξ k s).const_mul _).aemeasurable))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [lintegral_finsetSum' _ (fun s _ => ((hmeasξ k s).const_mul _).aemeasurable)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [lintegral_const_mul _ (hmeasξ k s)]
      _ ≤ ∑ k, ∑ s, ENNReal.ofReal ((2 * r * d) * (a k / t) ^ 2) *
            ENNReal.ofReal ((D.β k s * u) ^ 2 + D.β k s * u) +
          ENNReal.ofReal (2 * (A / t) ^ 2) * ENNReal.ofReal (C' * (1 + u) ^ 2) := by
        gcongr with k _ s _
        · have := poisson_sq 1 (fun ω t => (P.ξ k t ω : ℝ)) (P.ξ_poisson k) (D.β k s * u)
            (mul_nonneg (D.β_nonneg k s) hu0)
          simpa using this
        · refine le_trans (hC u hu0) (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ ENNReal.ofReal K := by
        have hC'0 : 0 ≤ C' := le_max_right _ _
        rw [hK, ENNReal.ofReal_add (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
          (fun s _ => mul_nonneg (by positivity) (by have := D.β_nonneg k s; positivity))))
          (by positivity)]
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg
          (fun s _ => mul_nonneg (by positivity) (by have := D.β_nonneg k s; positivity)))]
        gcongr with k _
        · rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => mul_nonneg (by positivity)
            (by have := D.β_nonneg k s; positivity))]
          gcongr with s _
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hb0 := D.β_nonneg k s
          have e : (2 * r * d) * (a k / t) ^ 2 * ((D.β k s * u) ^ 2 + D.β k s * u) =
              (2 * r * d) * (a k) ^ 2 * ((D.β k s * h) ^ 2 + D.β k s * h / t) := by
            rw [hu]; field_simp
          rw [e]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : D.β k s * h / t ≤ D.β k s * h := div_le_self (by positivity) ht1
          linarith
        · rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e : 2 * (A / t) ^ 2 * (C' * (1 + u) ^ 2) = 2 * A ^ 2 * (C' * (1 / t + h) ^ 2) := by
            rw [hu]; field_simp
          rw [e]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hC'0
          have : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1
          have h0 : 0 ≤ 1 / t + h := by positivity
          exact pow_le_pow_left₀ h0 (by linarith) 2

end Glue
end ProcessingNetworks.MArP.E7

open ProcessingNetworks.MArP in
theorem solution {I d r : ℕ} (D : MArPData I d r) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (P : MArPPrimitives D Ω) (h : ℝ) (hh : 0 ≤ h) :
    (∃! π : PMF (Fin d), ProcessingNetworks.Stability.IsStationaryDistribution
      (jumpMatrix D.generator) (exitRate D.Λ) π) ∧
    (∀ π : PMF (Fin d), ProcessingNetworks.Stability.IsStationaryDistribution
        (jumpMatrix D.generator) (exitRate D.Λ) π →
      ∀ᵐ ω, Tendsto
        (fun t : ℝ => fun i => (1 / t) * (arrivalProcess P (h * t) ω i : ℝ))
        atTop (nhds (fun i => arrivalRate D π i * h))) ∧
    IsUniformlyIntegrable
      (fun (t : Set.Ici (1 : ℝ)) ω =>
        (1 / (t : ℝ)) * ∑ i, (arrivalProcess P ((t : ℝ) * h) ω i : ℝ)) := by
  refine ⟨?_, ?_, ProcessingNetworks.MArP.E7.Glue.ui_part D P h hh⟩
  · haveI : Nonempty (Fin d) := ⟨D.p.support_nonempty.some⟩
    obtain ⟨π0, h0⟩ := ProcessingNetworks.MArP.E7.ctmc_stationary_exists D.generator
    refine ⟨π0, h0, fun π hπ => ?_⟩
    have A := ProcessingNetworks.MArP.E7.ctmc_slln_finite D.generator D.p P.armc D.irreducible π hπ
    have B := ProcessingNetworks.MArP.E7.ctmc_slln_finite D.generator D.p P.armc D.irreducible π0 h0
    obtain ⟨ω, hA, hB⟩ := (A.and B).exists
    ext s
    have := tendsto_nhds_unique (hA.1 s) (hB.1 s)
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 this
  · intro π hπ
    filter_upwards [ProcessingNetworks.MArP.E7.Glue.rate_limit D P π hπ] with ω hω
    rw [tendsto_pi_nhds]
    intro i
    rcases hh.lt_or_eq with hpos | hzero
    · exact ProcessingNetworks.MArP.E7.Glue.scale_time hpos (hω i)
    · subst hzero
      simp only [zero_mul, mul_zero]
      simpa using (tendsto_inv_atTop_zero.mul_const (arrivalProcess P 0 ω i : ℝ))
