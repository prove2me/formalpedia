-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_12_mix
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:51:30.827734+00:00
-- url     : https://prove2.me/submissions/ca84f39b-c040-47a7-84fa-f7f426937bea
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a9.hex_22.Thm_TFIMPhaseDiagram_Classical_theorem_12_run
import Theorems.hex_c0.hex_a5.Thm_TFIMPhaseDiagram_Classical_theorem_12_tv

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.T12TV
open TFIMPhaseDiagram.Classical

section Gen
variable {X : Type} [MeasurableSpace X]

lemma Z_bounds (P : Measure X) [IsProbabilityMeasure P] (U : X → ℝ) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂P ≠ 0 ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂P ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-B)) ∂P := by simp
      _ ≤ _ := lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).1))
  · apply ne_of_lt
    calc _ ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂P :=
          lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).2))
      _ < ∞ := by simp

lemma tilt_prob (P : Measure X) [IsProbabilityMeasure P] (U : X → ℝ) (hU : Measurable U) (B : ℝ)
    (hB : ∀ x, |U x| ≤ B) : IsProbabilityMeasure (tilt P U) := by
  obtain ⟨h0, ht⟩ := Z_bounds P U B hB
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 ht]

/-- the base law is a density times its tilt -/
lemma base_eq (P : Measure X) [IsProbabilityMeasure P] (U : X → ℝ) (hU : Measurable U) (B : ℝ)
    (hB : ∀ x, |U x| ≤ B) :
    (tilt P U).withDensity (fun x => (∫⁻ y, ENNReal.ofReal (Real.exp (U y)) ∂P) *
      ENNReal.ofReal (Real.exp (-U x))) = P := by
  obtain ⟨h0, ht⟩ := Z_bounds P U B hB
  set Z := ∫⁻ y, ENNReal.ofReal (Real.exp (U y)) ∂P with hZ
  have hm1 : Measurable (fun x => ENNReal.ofReal (Real.exp (U x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hU)
  have hm2 : Measurable (fun x => Z * ENNReal.ofReal (Real.exp (-U x))) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hU.neg))
  unfold tilt
  rw [withDensity_smul_measure, ← withDensity_mul _ hm1 hm2]
  have e : ((fun x => ENNReal.ofReal (Real.exp (U x))) * fun x => Z * ENNReal.ofReal (Real.exp (-U x))) =
      fun _ => Z := by
    funext x
    simp only [Pi.mul_apply]
    rw [mul_comm Z, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]
  rw [e, withDensity_const, smul_smul, ENNReal.inv_mul_cancel h0 ht, one_smul]

lemma base_ac (P : Measure X) [IsProbabilityMeasure P] (U : X → ℝ) (hU : Measurable U) (B : ℝ)
    (hB : ∀ x, |U x| ≤ B) : P ≪ tilt P U := by
  have h := withDensity_absolutelyContinuous (tilt P U)
    (fun x => (∫⁻ y, ENNReal.ofReal (Real.exp (U y)) ∂P) * ENNReal.ofReal (Real.exp (-U x)))
  rwa [base_eq P U hU B hB] at h

lemma kl_base_le (P : Measure X) [IsProbabilityMeasure P] (U : X → ℝ) (hU : Measurable U) (B : ℝ)
    (hB : ∀ x, |U x| ≤ B) : klDiv P (tilt P U) ≤ ENNReal.ofReal (2 * B) := by
  have hνp := tilt_prob P U hU B hB
  obtain ⟨h0, ht⟩ := Z_bounds P U B hB
  set Z := ∫⁻ y, ENNReal.ofReal (Real.exp (U y)) ∂P with hZ
  set h := fun x => Z * ENNReal.ofReal (Real.exp (-U x)) with hh
  have hm : Measurable h := measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hU.neg))
  have hbe := base_eq P U hU B hB
  have hac := base_ac P U hU B hB
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hrn : P.rnDeriv (tilt P U) =ᵐ[tilt P U] h := by
    have := Measure.rnDeriv_withDensity (tilt P U) hm
    rwa [hbe] at this
  have e1 : ∫⁻ x, ENNReal.ofReal (klFun (P.rnDeriv (tilt P U) x).toReal) ∂(tilt P U) =
      ∫⁻ x, ENNReal.ofReal (klFun (h x).toReal) ∂(tilt P U) :=
    lintegral_congr_ae (hrn.mono (fun x hx => by simp only [hx]))
  rw [e1]
  -- bounds on r = (h x).toReal
  have hZr : Z.toReal ≤ Real.exp B := by
    have : Z ≤ ENNReal.ofReal (Real.exp B) := by
      calc Z ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂P :=
            lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).2))
        _ = _ := by simp
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le this
  have hr : ∀ x, (h x).toReal = Z.toReal * Real.exp (-U x) := by
    intro x; simp only [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hZpos : 0 < Z.toReal := ENNReal.toReal_pos h0 ht
  have hrpos : ∀ x, 0 < (h x).toReal := fun x => by rw [hr]; exact mul_pos hZpos (Real.exp_pos _)
  have hrle : ∀ x, Real.log (h x).toReal ≤ 2 * B := by
    intro x
    rw [hr, Real.log_mul hZpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1 : Real.log Z.toReal ≤ B := by
      rw [Real.log_le_iff_le_exp hZpos]; exact hZr
    have h2 := (abs_le.mp (hB x)).1
    linarith
  have hpt : ∀ x, klFun (h x).toReal ≤ (h x).toReal * (2 * B) + 1 - (h x).toReal := by
    intro x; unfold klFun
    have := mul_le_mul_of_nonneg_left (hrle x) (hrpos x).le
    linarith
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure P
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x0)
  have hl1 : ∫⁻ x, h x ∂(tilt P U) = 1 := by
    have := congrArg (fun m : Measure X => m Set.univ) hbe
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at this
    exact this
  have hint : Integrable (fun x => (h x).toReal) (tilt P U) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [hl1]; simp)
  have hint1 : ∫ x, (h x).toReal ∂(tilt P U) = 1 := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm (by rw [hl1]; simp)), hl1]; simp
  have hI : Integrable (fun x => (h x).toReal * (2 * B) + 1 - (h x).toReal) (tilt P U) :=
    ((hint.mul_const (2 * B)).add (integrable_const 1)).sub hint
  have hnn : 0 ≤ᵐ[tilt P U] fun x => (h x).toReal * (2 * B) + 1 - (h x).toReal :=
    ae_of_all _ (fun x => le_trans (klFun_nonneg (hrpos x).le) (hpt x))
  calc ∫⁻ x, ENNReal.ofReal (klFun (h x).toReal) ∂(tilt P U)
      ≤ ∫⁻ x, ENNReal.ofReal ((h x).toReal * (2 * B) + 1 - (h x).toReal) ∂(tilt P U) :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hpt x))
    _ = ENNReal.ofReal (∫ x, ((h x).toReal * (2 * B) + 1 - (h x).toReal) ∂(tilt P U)) :=
        (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    _ = ENNReal.ofReal (2 * B) := by
        have hA2 : Integrable (fun x => (h x).toReal * (2 * B)) (tilt P U) := hint.mul_const _
        have hA : Integrable (fun x => (h x).toReal * (2 * B) + 1) (tilt P U) := hA2.add (integrable_const 1)
        rw [integral_sub hA hint, integral_add hA2 (integrable_const (1 : ℝ)), integral_mul_const, hint1,
          integral_const]
        simp

end Gen
section Fin
variable {n : ℕ} {A : Type} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]

lemma glauber_prob (hn : 0 < n) (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (V : (Fin n → A) → ℝ) (B : ℝ) (hB : ∀ x, |V x| ≤ B) (ρ : Measure (Fin n → A)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (glauberStep μ V ρ) := by
  constructor
  unfold glauberStep
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  have hk : ∀ i, (ρ.bind (fun x => (conditionalLaw μ V x i).map (fun y => Function.update x i y))) Set.univ = 1 := by
    intro i
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_finite _).aemeasurable]
    have h1 : ∀ x, ((conditionalLaw μ V x i).map (fun y => Function.update x i y)) Set.univ = 1 := by
      intro x
      rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
      have := tilt_prob (μ i) (fun y => V (Function.update x i y)) (measurable_of_finite _) B (fun y => hB _)
      exact this.measure_univ
    simp only [h1, lintegral_const, measure_univ, one_mul]
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hn',
    ENNReal.ofReal_one]

lemma run_prob (hn : 0 < n) (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)]
    (V : (Fin n → A) → ℝ) (B : ℝ) (hB : ∀ x, |V x| ≤ B) (ρ : Measure (Fin n → A)) [IsProbabilityMeasure ρ] :
    ∀ t, IsProbabilityMeasure (glauberRun μ V ρ t)
  | 0 => by simp only [glauberRun]; infer_instance
  | t + 1 => by
    have := run_prob hn μ V B hB ρ t
    simp only [glauberRun]
    exact glauber_prob hn μ V B hB _

end Fin

lemma specWeight_nonneg {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (s : Spins M) :
    0 ≤ specWeight K w s := by
  cases K with
  | ordinary k =>
    simp only [specWeight, cycleWeight]; split_ifs <;> positivity
  | parity a p =>
    simp only [specWeight, pathCycleWeight, cycleWeight, zeroCycleBase]
    split_ifs <;> positivity

lemma specLaw_prob {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (h : ValidCycle K w) :
    IsProbabilityMeasure (specLaw K w) := by
  constructor
  unfold specLaw finiteLaw specProb normalize
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => div_nonneg (specWeight_nonneg K w s)
    (Finset.sum_nonneg (fun y _ => specWeight_nonneg K w y))), ← Finset.sum_div, div_self h.2.ne',
    ENNReal.ofReal_one]

lemma W_bound {n M : ℕ} (hM : 0 < M) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Spins M) :
    |cycleInteraction J s| ≤ (1 / 2) * ∑ i, ∑ j, |J i j| := by
  unfold cycleInteraction
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hk : ∀ i j, |∑ k, spin (s i k) * spin (s j k)| ≤ M := by
    intro i j
    calc |∑ k, spin (s i k) * spin (s j k)| ≤ ∑ k : Fin M, |spin (s i k) * spin (s j k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _k : Fin M, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          unfold spin; split_ifs <;> norm_num
      _ = M := by simp
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * M))]
  calc 1 / (2 * (M : ℝ)) * |∑ i, ∑ j, J i j * ∑ k, spin (s i k) * spin (s j k)|
      ≤ 1 / (2 * (M : ℝ)) * ∑ i, ∑ j, |J i j| * M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hk i j) (abs_nonneg _)
    _ = (1 / 2) * ∑ i, ∑ j, |J i j| := by
        rw [show (∑ i, ∑ j, |J i j| * (M : ℝ)) = (∑ i, ∑ j, |J i j|) * M by simp [Finset.sum_mul]]
        field_simp

lemma numeric (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : q < 1) (L : ℕ) (hL : 1 ≤ L) (B2 : ℝ) (hB2 : 0 ≤ B2)
    (hBL : B2 ≤ L) (ε : ℝ) (he0 : 0 < ε) (he1 : ε < 1) (t : ℕ)
    (ht : (t : ℝ) ≥ 2 * (1 / (1 - q)) * n * Real.log ((L : ℝ) / ε)) :
    ENNReal.ofReal (1 - 1 / ((1 / (1 - q)) * n)) ^ t * ENNReal.ofReal B2 ≤ ENNReal.ofReal (ε ^ 2) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1q : 0 < 1 - q := by linarith
  set x := 1 / ((1 / (1 - q)) * n) with hx
  have hxpos : 0 < x := by positivity
  have hlog : 0 < Real.log ((L : ℝ) / ε) := Real.log_pos (by rw [lt_div_iff₀ he0]; linarith)
  have hxt : 2 * Real.log ((L : ℝ) / ε) ≤ x * t := by
    have : x * (2 * (1 / (1 - q)) * n * Real.log ((L : ℝ) / ε)) = 2 * Real.log ((L : ℝ) / ε) := by
      rw [hx]; field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_left ht hxpos.le
  have ht1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    subst this
    simp at hxt; linarith
  by_cases hf : 1 - x ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hf, zero_pow (by omega), zero_mul]; exact zero_le
  · rw [not_le] at hf
    rw [← ENNReal.ofReal_pow hf.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hfx : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
    have hpow : (1 - x) ^ t ≤ Real.exp (-(x * t)) := by
      calc (1 - x) ^ t ≤ Real.exp (-x) ^ t := pow_le_pow_left₀ hf.le hfx t
        _ = Real.exp (-(x * t)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp : Real.exp (-(x * t)) ≤ (ε / L) ^ 2 := by
      calc Real.exp (-(x * t)) ≤ Real.exp (-(2 * Real.log ((L : ℝ) / ε))) := Real.exp_le_exp.mpr (by linarith)
        _ = (ε / L) ^ 2 := by
          rw [show -(2 * Real.log ((L : ℝ) / ε)) = 2 * Real.log (ε / L) by
            rw [Real.log_div (by positivity) he0.ne', Real.log_div he0.ne' (by positivity)]; ring]
          rw [show 2 * Real.log (ε / L) = (2 : ℕ) * Real.log (ε / L) by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
    calc (1 - x) ^ t * B2 ≤ (ε / L) ^ 2 * L := by
          apply mul_le_mul (hpow.trans hexp) hBL hB2 (by positivity)
      _ = ε ^ 2 / L := by field_simp
      _ ≤ ε ^ 2 := div_le_self (by positivity) hLr

end TFIMPhaseDiagram.Classical.T12TV

namespace TFIMPhaseDiagram.Classical.T12M
open TFIMPhaseDiagram.Classical

lemma abs_real_le_one {X : Type} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (E : Set X) : |P.real E - Q.real E| ≤ 1 := by
  have h1 : P.real E ≤ 1 := measureReal_le_one
  have h2 : Q.real E ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real E := measureReal_nonneg
  have h4 : 0 ≤ Q.real E := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

lemma le_tv' {X : Type} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (E : Set X) (hE : MeasurableSet E) : |P.real E - Q.real E| ≤ tv P Q := by
  unfold tv
  refine le_csSup ⟨1, ?_⟩ ⟨E, hE, rfl⟩
  rintro r ⟨F, -, rfl⟩
  exact abs_real_le_one P Q F

lemma tv_triangle {X : Type} [MeasurableSpace X] (P Q R : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] : tv P R ≤ tv P Q + tv Q R := by
  unfold tv
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨E, hE, rfl⟩
  have h1 := le_tv' P Q E hE
  have h2 := le_tv' Q R E hE
  unfold tv at h1 h2
  calc |P.real E - R.real E| ≤ |P.real E - Q.real E| + |Q.real E - R.real E| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

end TFIMPhaseDiagram.Classical.T12M

open TFIMPhaseDiagram.Classical in
theorem solution :
  ∃ (Pmix : RAMProgram) (a : ℕ), Admissible Pmix ∧ 0 < a ∧
    ∀ (n M : ℕ), 0 < n → 3 ≤ M →
    ∀ (K : Fin n → CycleParameters M) (w : Fin n → Fin M → Field),
    (∀ i, ValidCycle (K i) (w i)) →
    ∀ (J : Matrix (Fin n) (Fin n) ℝ), J.IsSymm →
    ∀ η : ℝ, 0 ≤ η → (∀ i, BoundedCycle η (K i)) →
    ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam*spectralWidth J*alphaMesh M η < 1 →
      let L := annealingLength J
      let μ := systemTilt K w J lam
      let C := 1/(1-lam*spectralWidth J*alphaMesh M η)
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        SamplesSystem Pmix (mixingBudget a n M C L ε) n M (systemInput K w J ++ [lam,ε]) μ ε := by
  obtain ⟨P, a, hP, ha, hrun⟩ := theorem_12_run
  refine ⟨P, a, hP, ha, ?_⟩
  intro n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 hsub L μ C ε he0 he1
  obtain ⟨t, ht, hh, hmeas, htv0⟩ := hrun n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 hsub ε he0 he1
  refine ⟨hh, hmeas, ?_⟩
  have htv := theorem_12_tv n M hn hM K w hval J hJ η hη hbd lam hl0 hl1 hsub ε he0 he1 t ht
  have hspec : ∀ i, IsProbabilityMeasure (specLaw (K i) (w i)) := fun i => T12TV.specLaw_prob _ _ (hval i)
  have hπp : IsProbabilityMeasure (systemBase K w) := by
    show IsProbabilityMeasure (Measure.pi (fun i => specLaw (K i) (w i))); infer_instance
  set B := (1 / 2) * ∑ i, ∑ j, |J i j| with hB_def
  have hM0 : 0 < M := by omega
  have hU : ∀ s : Fin n → Spins M, |lam * cycleInteraction J s| ≤ B := by
    intro s
    rw [abs_mul, abs_of_nonneg hl0]
    calc lam * |cycleInteraction J s| ≤ 1 * |cycleInteraction J s| :=
          mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)
      _ ≤ B := by rw [one_mul]; exact T12TV.W_bound hM0 J s
  have hμp : IsProbabilityMeasure μ := T12TV.tilt_prob _ _ (measurable_of_finite _) B hU
  have hrp : IsProbabilityMeasure (systemRun K w J lam (systemBase K w) t) :=
    T12TV.run_prob hn _ _ B hU _ t
  have hlp : IsProbabilityMeasure (MatMulTimeLP.tapeLaw.map (vectorOutput P (systemInput K w J ++ [lam, ε]) (mixingBudget a n M C L ε) n M)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  calc tv (MatMulTimeLP.tapeLaw.map (vectorOutput P (systemInput K w J ++ [lam, ε]) (mixingBudget a n M C L ε) n M)) μ
      ≤ tv (MatMulTimeLP.tapeLaw.map (vectorOutput P (systemInput K w J ++ [lam, ε]) (mixingBudget a n M C L ε) n M))
          (systemRun K w J lam (systemBase K w) t) + tv (systemRun K w J lam (systemBase K w) t) μ :=
        T12M.tv_triangle _ _ _
    _ ≤ 0 + ε := add_le_add htv0 htv
    _ = ε := zero_add ε
