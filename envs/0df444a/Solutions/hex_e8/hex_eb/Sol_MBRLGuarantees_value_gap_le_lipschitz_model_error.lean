-- Prove2me | solution 1 for MBRLGuarantees.value_gap_le_lipschitz_model_error
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:40:42.480286+00:00
-- url     : https://prove2.me/submissions/d4ab6221-7a87-40fb-b1aa-393c4fe28d02

import Mathlib
import Definitions.hex_81.hex_60.Def_MBRLGuarantees_Basic

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MBRLGuarantees

theorem _root_.solution {S A E : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (ι : S → E) (hι : Function.Injective ι) (hιm : Measurable ι)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S × A → ℝ) (hRm : Measurable R) (hRb : ∃ C, ∀ x, |R x| ≤ C)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (pi : Kernel S A) [IsMarkovKernel pi]
    (mstar mhat : S × A → S) (hmstar : Measurable mstar) (hmhat : Measurable mhat) (L : ℝ)
    (hL : ∀ s s', |stateValue γ R pi (Kernel.deterministic mhat hmhat) s -
      stateValue γ R pi (Kernel.deterministic mhat hmhat) s'| ≤ L * ‖ι s - ι s'‖) :
    ENNReal.ofReal |value γ R μ₀ pi (Kernel.deterministic mhat hmhat) -
        value γ R μ₀ pi (Kernel.deterministic mstar hmstar)| ≤
      ENNReal.ofReal (kappa γ * L) *
        ∫⁻ s, ∫⁻ a, ENNReal.ofReal ‖ι (mhat (s, a)) - ι (mstar (s, a))‖ ∂(pi s)
          ∂(occ γ μ₀ pi (Kernel.deterministic mstar hmstar)) := by
  obtain ⟨C, hC⟩ := hRb
  have hgeom := summable_geometric_of_lt_one hγ0 hγ1
  have hi (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (iterKernel P n) := by
    induction n with
    | zero => change IsMarkovKernel Kernel.id; infer_instance
    | succ n ih => change IsMarkovKernel (P ∘ₖ iterKernel P n); infer_instance
  have hr : Measurable (expReward R pi) := hRm.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hrb (s : S) : ‖expReward R pi s‖ ≤ C := by
    simpa [expReward] using norm_integral_le_of_norm_le_const
      (μ := pi s) (f := fun a => R (s,a)) (Filter.Eventually.of_forall fun a => hC (s,a))
  have ht (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) (s : S) :
      ‖γ^n * ∫ y, expReward R pi y ∂(iterKernel P n s)‖ ≤ γ^n*C := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ0 n)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ0 n)
    simpa using norm_integral_le_of_norm_le_const (μ := iterKernel P n s)
      (Filter.Eventually.of_forall hrb)
  have hsum (P : Kernel S S) [IsMarkovKernel P] (s : S) :
      Summable fun n : ℕ => γ^n * ∫ y, expReward R pi y ∂(iterKernel P n s) :=
    (hgeom.mul_right C).of_norm_bounded (fun n => ht P n s)
  have hV (N : Kernel (S × A) S) [IsMarkovKernel N] :
      Measurable (stateValue γ R pi N) := by
    letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
    exact Measurable.tsum fun n => measurable_const.mul
      (hr.stronglyMeasurable.integral_kernel (κ := iterKernel (stateKernel pi N) n)).measurable
  have hVB (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
      ‖stateValue γ R pi N s‖ ≤ (1-γ)⁻¹*C := by
    letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
    unfold stateValue
    calc
      _ ≤ ∑' n : ℕ, γ^n*C := tsum_of_norm_bounded (hgeom.mul_right C).hasSum (fun n => ht _ n s)
      _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1]
  have hpoint (s : S) (a : A) :
      |gapFn γ R pi (Kernel.deterministic mhat hmhat) (Kernel.deterministic mstar hmstar) s a| ≤
        L * ‖ι (mhat (s,a)) - ι (mstar (s,a))‖ := by
    simpa only [gapFn, Kernel.deterministic_apply, integral_dirac' _ _ (hV _).stronglyMeasurable]
      using hL (mhat (s,a)) (mstar (s,a))
  let Mh := Kernel.deterministic mhat hmhat
  let Ms := Kernel.deterministic mstar hmstar
  let G := gapFn γ R pi Mh Ms
  let ρ := occ γ μ₀ pi Ms
  let d (s : S) (a : A) := ‖ι (mhat (s,a)) - ι (mstar (s,a))‖
  have houter : ‖∫ s, ∫ a, G s a ∂(pi s) ∂ρ‖ₑ ≤
      ENNReal.ofReal L * ∫⁻ s, ∫⁻ a, ENNReal.ofReal (d s a) ∂(pi s) ∂ρ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro a
    change ‖G s a‖ₑ ≤ ENNReal.ofReal L * ENNReal.ofReal ‖ι (mhat (s,a)) - ι (mstar (s,a))‖
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul' (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hpoint s a)
  have hκ : 0 ≤ kappa γ := div_nonneg hγ0 (sub_nonneg.mpr hγ1.le)
  suffices hident : value γ R μ₀ pi Mh - value γ R μ₀ pi Ms =
      kappa γ * ∫ s, ∫ a, G s a ∂(pi s) ∂ρ by
    change ENNReal.ofReal |value γ R μ₀ pi Mh - value γ R μ₀ pi Ms| ≤ _
    rw [hident, abs_mul, abs_of_nonneg hκ, ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hκ,
      ← Real.enorm_eq_ofReal_abs, mul_assoc]
    gcongr
  let M := Ms
  let Mhat := Mh
  have hright (P : Kernel S S) (n : ℕ) : iterKernel P (n+1) = iterKernel P n ∘ₖ P := by
    induction n with
    | zero => simp [iterKernel]
    | succ n ih =>
      conv_lhs => rw [iterKernel, ih, ← Kernel.comp_assoc]
      rfl
  have hterm (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) :
      Measurable fun x => γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n x) :=
    measurable_const.mul (hr.stronglyMeasurable.integral_kernel (κ := iterKernel P n)).measurable
  have hinter (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) [IsProbabilityMeasure ν] :
      (∫ x, ∑' n : ℕ, γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n x) ∂ν) =
      ∑' n : ℕ, γ ^ n * ∫ x, ∫ y, expReward R pi y ∂(iterKernel P n x) ∂ν := by
    rw [← integral_tsum_of_summable_integral_norm]
    · simp_rw [integral_const_mul]
    · intro n
      exact Integrable.of_bound (hterm P n).aestronglyMeasurable _ (Filter.Eventually.of_forall (ht P n))
    · apply (hgeom.mul_right C).of_norm_bounded
      intro n
      simpa using norm_integral_le_of_norm_le_const (μ := ν)
        (f := fun x => ‖γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n x)‖)
        (Filter.Eventually.of_forall fun x => (norm_norm _).le.trans (ht P n x))
  have hbell (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
      stateValue γ R pi N s = expReward R pi s +
        γ * ∫ x, stateValue γ R pi N x ∂(stateKernel pi N s) := by
    let P := stateKernel pi N
    letI : IsMarkovKernel P := by dsimp [P, stateKernel]; infer_instance
    change (∑' n : ℕ, γ ^ n * ∫ y, expReward R pi y ∂(iterKernel P n s)) = _
    rw [(hsum P s).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, iterKernel, Kernel.id_apply,
      integral_dirac' _ _ hr.stronglyMeasurable]
    congr 1
    unfold stateValue
    rw [hinter P (P s), ← tsum_mul_left]
    apply tsum_congr
    intro n
    change γ ^ (n+1) * (∫ y, expReward R pi y ∂(iterKernel P (n+1) s)) = _
    rw [hright, Kernel.integral_comp, pow_succ]
    · ring
    · exact Integrable.of_bound hr.aestronglyMeasurable C (Filter.Eventually.of_forall hrb)
  have hprob (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) [IsProbabilityMeasure ν] :
      IsProbabilityMeasure (discOcc γ P ν) := by
    have hmass (n : ℕ) : ν.bind (iterKernel P n) Set.univ = 1 := by
      change (iterKernel P n ∘ₘ ν) Set.univ = 1
      exact measure_univ
    constructor
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ,
      smul_eq_mul, hmass, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (pow_nonneg hγ0) (summable_geometric_of_lt_one hγ0 hγ1),
      tsum_geometric_of_lt_one hγ0 hγ1, ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ1.le),
      mul_inv_cancel₀ (sub_ne_zero.mpr hγ1.ne'), ENNReal.ofReal_one]
  have balance (P : Kernel S S) [IsMarkovKernel P] :
      discOcc γ P μ₀ = ENNReal.ofReal (1-γ) • μ₀ +
        ENNReal.ofReal γ • (P ∘ₘ discOcc γ P μ₀) := by
    let ν (n : ℕ) := iterKernel P n ∘ₘ μ₀
    have hz : ν 0 = μ₀ := Measure.bind_dirac
    have hsuc (n : ℕ) : ν (n+1) = P ∘ₘ ν n := Measure.comp_assoc.symm
    ext B hB
    have step (n : ℕ) : ∫⁻ x, P x B ∂(ν n) = ν (n+1) B := by
      rw [hsuc, Measure.bind_apply hB P.aemeasurable]
    simp only [discOcc, Measure.smul_apply, Measure.add_apply, Measure.sum_apply _ hB,
      Measure.bind_apply hB P.aemeasurable, lintegral_smul_measure, lintegral_sum_measure,
      smul_eq_mul]
    change ENNReal.ofReal (1-γ) * (∑' n, ENNReal.ofReal (γ^n) * ν n B) =
      ENNReal.ofReal (1-γ) * μ₀ B + ENNReal.ofReal γ * (ENNReal.ofReal (1-γ) *
        ∑' n, ENNReal.ofReal (γ^n) * ∫⁻ x, P x B ∂ν n)
    simp_rw [step]
    rw [tsum_eq_zero_add' (f := fun n : ℕ => ENNReal.ofReal (γ^n) * ν n B) ENNReal.summable]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, hz, pow_succ,
      ENNReal.ofReal_mul (pow_nonneg hγ0 _)]
    simp_rw [mul_right_comm (ENNReal.ofReal (γ ^ _)) (ENNReal.ofReal γ) _]
    rw [ENNReal.tsum_mul_right]
    rw [mul_add]
    ac_rfl
  let P := stateKernel pi M
  let ρ := discOcc γ P μ₀
  letI : IsMarkovKernel P := by dsimp [P, stateKernel]; infer_instance
  letI : IsProbabilityMeasure ρ := hprob P μ₀
  let V := stateValue γ R pi
  let K (N : Kernel (S × A) S) (U : Kernel (S × A) S) (s : S) :=
    ∫ x, V U x ∂(stateKernel pi N s)
  have intV (U : Kernel (S × A) S) [IsMarkovKernel U] (ν : Measure S) [IsFiniteMeasure ν] :
      Integrable (V U) ν := Integrable.of_bound (hV U).aestronglyMeasurable _ (Filter.Eventually.of_forall (hVB U))
  have intK (N U : Kernel (S × A) S) [IsMarkovKernel N] [IsMarkovKernel U]
      (ν : Measure S) [IsFiniteMeasure ν] : Integrable (K N U) ν := by
    letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
    apply Integrable.of_bound (hV U).stronglyMeasurable.integral_kernel.aestronglyMeasurable ((1-γ)⁻¹*C)
    exact Filter.Eventually.of_forall fun s => by
      simpa [K] using norm_integral_le_of_norm_le_const (μ := stateKernel pi N s)
        (f := V U) (Filter.Eventually.of_forall (hVB U))
  have hweak (U : Kernel (S × A) S) [IsMarkovKernel U] :
      (∫ x, V U x ∂ρ) = (1-γ) * value γ R μ₀ pi U + γ * ∫ s, K M U s ∂ρ := by
    have heq := congrArg (fun ν : Measure S => ∫ x, V U x ∂ν) (balance P)
    change (∫ x, V U x ∂ρ) = ∫ x, V U x ∂(_ + _) at heq
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure] at heq
    · simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le), ENNReal.toReal_ofReal hγ0,
        smul_eq_mul] at heq
      rw [heq]
      congr 2
      change (∫ x, V U x ∂(P ∘ₘ ρ)) = _
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
      · rfl
      · exact intV _ _
    · exact (intV U μ₀).smul_measure ENNReal.ofReal_ne_top
    · exact (intV U (P ∘ₘ ρ)).smul_measure ENNReal.ofReal_ne_top
  have hbint (U : Kernel (S × A) S) [IsMarkovKernel U] :
      (∫ x, V U x ∂ρ) = (∫ s, expReward R pi s ∂ρ) + γ * ∫ s, K U U s ∂ρ := by
    simp_rw [show V U = (fun s => expReward R pi s + γ * K U U s) from funext (hbell U)]
    rw [integral_add, integral_const_mul]
    · exact Integrable.of_bound hr.aestronglyMeasurable _ (Filter.Eventually.of_forall hrb)
    · exact (intK U U ρ).const_mul _
  have hstep (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
      K N Mhat s = ∫ a, ∫ x, V Mhat x ∂(N (s,a)) ∂(pi s) := by
    unfold K stateKernel
    rw [Kernel.snd_apply, integral_map measurable_snd.aemeasurable (hV Mhat).aestronglyMeasurable,
      ProbabilityTheory.integral_compProd]
    exact Integrable.of_bound ((hV Mhat).comp measurable_snd).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun z => hVB Mhat z.2)
  have hint (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
      Integrable (fun a => ∫ x, V Mhat x ∂(N (s,a))) (pi s) := by
    apply Integrable.of_bound (((hV Mhat).stronglyMeasurable.integral_kernel).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable ((1-γ)⁻¹*C)
    exact Filter.Eventually.of_forall fun a => by
      simpa using norm_integral_le_of_norm_le_const (μ := N (s,a)) (f := V Mhat)
        (Filter.Eventually.of_forall (hVB Mhat))
  have hg (s : S) : (∫ a, gapFn γ R pi Mhat M s a ∂(pi s)) = K Mhat Mhat s - K M Mhat s := by
    rw [hstep, hstep, ← integral_sub (hint Mhat s) (hint M s)]
    rfl
  change value γ R μ₀ pi Mhat - value γ R μ₀ pi M = kappa γ * ∫ s, ∫ a, gapFn γ R pi Mhat M s a ∂(pi s) ∂ρ
  simp_rw [hg]
  change _ = kappa γ * ∫ s, K Mhat Mhat s - K M Mhat s ∂ρ
  rw [integral_sub (intK _ _ _) (intK _ _ _), kappa]
  field_simp [sub_ne_zero.mpr hγ1.ne']
  linarith [hweak Mhat, hweak M, hbint Mhat, hbint M]

end MBRLGuarantees
