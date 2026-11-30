-- Prove2me | solution 1 for MBRLGuarantees.dChi_discrepancy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:39:21.652541+00:00
-- url     : https://prove2.me/submissions/76e63a9c-2025-4758-bee9-33a977855029

import Mathlib
import Definitions.hex_81.hex_60.Def_MBRLGuarantees_Basic

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace MBRLGuarantees

theorem _root_.solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S × A → ℝ) (hRm : Measurable R) (hRb : ∃ C, ∀ x, |R x| ≤ C)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (Mstar : Kernel (S × A) S) [IsMarkovKernel Mstar]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    (∀ (piref pi : Kernel S A) (Mhat : Kernel (S × A) S), IsMarkovKernel piref →
      IsMarkovKernel pi → IsMarkovKernel Mhat → Measurable (fun s => chiSq (pi s) (piref s)) →
      dChi γ μ₀ Mstar pi piref ≤ ENNReal.ofReal δ →
      value γ R μ₀ pi Mhat -
          ((1 - γ)⁻¹ * epsOne γ R μ₀ Mstar piref pi Mhat +
            ((1 - γ) ^ 2)⁻¹ * Real.sqrt δ * Real.sqrt (epsTwo γ R μ₀ Mstar piref pi Mhat) +
            ((1 - γ) ^ (5 / 2 : ℝ))⁻¹ * δ ^ (3 / 4 : ℝ) * epsMax γ R Mstar pi Mhat) ≤
        value γ R μ₀ pi Mstar) ∧
    (∀ piref pi : Kernel S A, IsMarkovKernel piref → IsMarkovKernel pi →
      (1 - γ)⁻¹ * epsOne γ R μ₀ Mstar piref pi Mstar +
          ((1 - γ) ^ 2)⁻¹ * Real.sqrt δ * Real.sqrt (epsTwo γ R μ₀ Mstar piref pi Mstar) +
          ((1 - γ) ^ (5 / 2 : ℝ))⁻¹ * δ ^ (3 / 4 : ℝ) * epsMax γ R Mstar pi Mstar = 0) := by
  classical
  constructor
  swap
  · intro piref pi _ _
    simp [epsOne, epsTwo, epsMax, gapState, gapFn]
  intro piref pi Mhat href hpi hhat hm hd
  have hfirst := (le_max_left _ _).trans hd
  have hsecond := (le_max_right _ _).trans hd
  have reweight (P : Kernel S S) [IsMarkovKernel P] (μ : Measure S) :
      discOcc γ P (P ∘ₘ discOcc γ P μ) = reweightedOcc γ P μ := by
    have join (i j : ℕ) : iterKernel P i ∘ₖ iterKernel P j = iterKernel P (i+j) := by
      induction i with
      | zero => simp [iterKernel]
      | succ i ih => rw [Nat.succ_add, iterKernel, Kernel.comp_assoc, ih, iterKernel]
    have eqsum (u : ℕ → ℝ≥0∞) : (∑' i : ℕ, ∑' j : ℕ, u (i+j)) =
        ∑' n : ℕ, (n+1 : ℕ) * u n := by
      rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => u (p.1+p.2)),
        ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma' ]
      apply tsum_congr
      intro n
      change (∑' p : ↥(Finset.HasAntidiagonal.antidiagonal n), u (p.val.1+p.val.2)) = _
      simp only [fun p : ↥(Finset.HasAntidiagonal.antidiagonal n) => Finset.HasAntidiagonal.mem_antidiagonal.mp p.property]
      simp [tsum_fintype, nsmul_eq_mul]
    let w (i : ℕ) := ENNReal.ofReal (γ ^ i)
    let c := ENNReal.ofReal (1-γ)
    let ν (n : ℕ) := iterKernel P n ∘ₘ μ
    have split (K : Kernel S S) (η : Measure S) (B : Set S) (hB : MeasurableSet B) :
        (K ∘ₘ discOcc γ P η) B = c * ∑' i, w i * ((K ∘ₖ iterKernel P i) ∘ₘ η) B := by
      simp only [← Measure.comp_assoc, Measure.bind_apply hB K.aemeasurable, discOcc,
        lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul, c, w]
    have iter (i j : ℕ) : (iterKernel P i ∘ₖ P) ∘ₖ iterKernel P j = iterKernel P (i+j+1) := by
      rw [Kernel.comp_assoc]
      change iterKernel P i ∘ₖ iterKernel P (j+1) = _
      rw [join, Nat.add_assoc]
    ext B hB
    change c * (Measure.sum fun i => w i • ((iterKernel P i) ∘ₘ (P ∘ₘ discOcc γ P μ))) B = _
    simp only [Measure.sum_apply _ hB, Measure.smul_apply, smul_eq_mul, Measure.comp_assoc, split _ μ B hB, iter]
    have term (i : ℕ) : w i * (c * ∑' j, w j * ν (i+j+1) B) =
        c * ∑' j, w (i+j) * ν (i+j+1) B := by
      rw [mul_left_comm, ← ENNReal.tsum_mul_left]
      congr 1
      apply tsum_congr
      intro j
      simp [w, pow_add, ENNReal.ofReal_mul (pow_nonneg hγ0 _), mul_assoc]
    change c * (∑' i, w i * (c * ∑' j, w j * ν (i+j+1) B)) = _
    simp_rw [term]
    rw [ENNReal.tsum_mul_left, eqsum (fun n => w n * ν (n+1) B)]
    simp only [reweightedOcc, Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul,
      ENNReal.ofReal_pow (sub_nonneg.mpr hγ1.le), ← mul_assoc, ← sq]
    congr 1
    apply tsum_congr
    intro n
    simp [ν, w, ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)+1), ENNReal.ofReal_add,
      mul_assoc]
  have hκ : 0 ≤ kappa γ := div_nonneg hγ0 (sub_nonneg.mpr hγ1.le)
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
  let P := stateKernel pi Mstar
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
      (∫ x, V U x ∂ρ) = (1-γ) * value γ R μ₀ pi U + γ * ∫ s, K Mstar U s ∂ρ := by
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
  have hg (s : S) : (∫ a, gapFn γ R pi Mhat Mstar s a ∂(pi s)) = K Mhat Mhat s - K Mstar Mhat s := by
    rw [hstep, hstep, ← integral_sub (hint Mhat s) (hint Mstar s)]
    rfl
  let G := gapState γ R pi Mhat Mstar
  have tel : value γ R μ₀ pi Mhat - value γ R μ₀ pi Mstar = kappa γ * ∫ s, G s ∂ρ := by
    change _ = kappa γ * ∫ s, ∫ a, gapFn γ R pi Mhat Mstar s a ∂(pi s) ∂ρ
    simp_rw [hg]
    change _ = kappa γ * ∫ s, K Mhat Mhat s - K Mstar Mhat s ∂ρ
    rw [integral_sub (intK _ _ _) (intK _ _ _), kappa]
    field_simp [sub_ne_zero.mpr hγ1.ne']
    linarith [hweak Mhat, hweak Mstar, hbint Mhat, hbint Mstar]
  let e (s : S) := |G s|
  have kmeas (N : Kernel (S × A) S) [IsMarkovKernel N] : Measurable (K N Mhat) := by
    letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
    exact (hV Mhat).stronglyMeasurable.integral_kernel.measurable
  have kbound (N : Kernel (S × A) S) [IsMarkovKernel N] (s : S) :
      ‖K N Mhat s‖ ≤ (1-γ)⁻¹*C := by
    letI : IsMarkovKernel (stateKernel pi N) := by unfold stateKernel; infer_instance
    simpa [K] using norm_integral_le_of_norm_le_const (μ := stateKernel pi N s)
      (f := V Mhat) (Filter.Eventually.of_forall (hVB Mhat))
  have geq : G = fun s => K Mhat Mhat s - K Mstar Mhat s := funext hg
  have gm : Measurable G := geq ▸ (kmeas Mhat).sub (kmeas Mstar)
  have he : Measurable e := gm.abs
  let T := epsMax γ R Mstar pi Mhat
  have eb (s : S) : e s ≤ T := by
    apply le_ciSup (f := e) _ s
    refine ⟨(1-γ)⁻¹*C + (1-γ)⁻¹*C, ?_⟩
    rintro _ ⟨x,rfl⟩
    change ‖G x‖ ≤ _
    rw [geq]
    exact (norm_sub_le _ _).trans (add_le_add (kbound Mhat x) (kbound Mstar x))

  let P' := P
  let P := stateKernel piref Mstar
  letI : IsMarkovKernel P := by dsimp [P,stateKernel]; infer_instance
  letI : IsMarkovKernel P' := by dsimp [P']; infer_instance
  have cs (ν : Measure S) (u v : S → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
      (∫⁻ x, u x * v x ∂ν) ≤ (∫⁻ x, u x ^ 2 ∂ν) ^ (1/2 : ℝ) *
        (∫⁻ x, v x ^ 2 ∂ν) ^ (1/2 : ℝ) := by
    have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp hu.aemeasurable hv.aemeasurable
  have csA (ν : Measure A) (u v : A → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
      (∫⁻ x, u x * v x ∂ν) ≤ (∫⁻ x, u x ^ 2 ∂ν) ^ (1/2 : ℝ) *
        (∫⁻ x, v x ^ 2 ∂ν) ^ (1/2 : ℝ) := by
    have hp : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa only [Pi.mul_apply, ENNReal.rpow_two] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hp hu.aemeasurable hv.aemeasurable
  have square (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r^2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have rowBound (p q : Measure A) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
      (hac : p ≪ q) (g : A → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      ‖(∫ x, g x ∂p) - ∫ x, g x ∂q‖ₑ ≤ chiSq p q ^ (1/2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂q) ^ (1/2 : ℝ) := by
    have hint (ν : Measure A) [IsProbabilityMeasure ν] : Integrable g ν :=
      Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
    let r := fun x => (p.rnDeriv q x).toReal - 1
    have hr : Measurable r := (Measure.measurable_rnDeriv p q).ennreal_toReal.sub measurable_const
    have heq : (∫ x, g x ∂p) - ∫ x, g x ∂q = ∫ x, r x * g x ∂q := by
      simp only [r, sub_mul, one_mul]
      rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hac).mpr (hint p)) (hint q),
        integral_toReal_rnDeriv_mul hac]
    rw [heq, chiSq, if_pos hac]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simpa only [enorm_mul, square, r] using csA q (fun x => ‖r x‖ₑ) (fun x => ‖g x‖ₑ)
      hr.enorm hg.enorm
  have balance (P : Kernel S S) [IsMarkovKernel P] (η : Measure S) :
      discOcc γ P η = ENNReal.ofReal (1-γ) • η +
        ENNReal.ofReal γ • (P ∘ₘ discOcc γ P η) := by
    let ν (n : ℕ) := iterKernel P n ∘ₘ η
    have hz : ν 0 = η := Measure.bind_dirac
    have hsuc (n : ℕ) : ν (n+1) = P ∘ₘ ν n := Measure.comp_assoc.symm
    ext B hB
    have step (n : ℕ) : ∫⁻ x, P x B ∂(ν n) = ν (n+1) B := by
      rw [hsuc, Measure.bind_apply hB P.aemeasurable]
    simp only [discOcc, Measure.smul_apply, Measure.add_apply, Measure.sum_apply _ hB,
      Measure.bind_apply hB P.aemeasurable, lintegral_smul_measure, lintegral_sum_measure,
      smul_eq_mul]
    change ENNReal.ofReal (1-γ) * (∑' n, ENNReal.ofReal (γ^n) * ν n B) =
      ENNReal.ofReal (1-γ) * η B + ENNReal.ofReal γ * (ENNReal.ofReal (1-γ) *
        ∑' n, ENNReal.ofReal (γ^n) * ∫⁻ x, P x B ∂ν n)
    simp_rw [step]
    rw [tsum_eq_zero_add' (f := fun n : ℕ => ENNReal.ofReal (γ^n) * ν n B) ENNReal.summable]
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, hz, pow_succ,
      ENNReal.ofReal_mul (pow_nonneg hγ0 _)]
    simp_rw [mul_right_comm (ENNReal.ofReal (γ ^ _)) (ENNReal.ofReal γ) _]
    rw [ENNReal.tsum_mul_right]
    rw [mul_add]
    ac_rfl
  have shift (T : Kernel S S) [IsMarkovKernel T] (η : Measure S) :
      T ∘ₘ discOcc γ T η = discOcc γ T (T ∘ₘ η) := by
    ext B hB
    have step (n : ℕ) : (T ∘ₘ (iterKernel T n ∘ₘ η)) = iterKernel T n ∘ₘ (T ∘ₘ η) := by
      rw [Measure.comp_assoc, Measure.comp_assoc]
      exact congrArg (fun k : Kernel S S => k ∘ₘ η) (hright T n)
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ hB, Measure.bind_apply hB
      T.aemeasurable, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
    congr 1
    apply tsum_congr
    intro n
    congr 1
    simpa only [Measure.bind_apply hB T.aemeasurable] using congrArg (fun m : Measure S => m B) (step n)
  let W : Kernel S S := ⟨fun x => discOcc γ P' (Measure.dirac x), by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ hB,
      Measure.dirac_bind (iterKernel P' _).measurable, smul_eq_mul]
    exact measurable_const.mul (Measurable.tsum fun n => measurable_const.mul
      ((iterKernel P' n).measurable_coe hB))⟩
  haveI : IsMarkovKernel W := ⟨fun x => hprob P' (Measure.dirac x)⟩
  have reprW (η : Measure S) : W ∘ₘ η = discOcc γ P' η := by
    ext B hB
    rw [Measure.bind_apply hB W.aemeasurable]
    change (∫⁻ x, discOcc γ P' (Measure.dirac x) B ∂η) = _
    simp only [discOcc, Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul,
      Measure.dirac_bind (iterKernel P' _).measurable]
    rw [lintegral_const_mul, lintegral_tsum]
    · congr 1
      apply tsum_congr
      intro n
      rw [lintegral_const_mul, Measure.bind_apply hB (iterKernel P' n).aemeasurable]
      exact (iterKernel P' n).measurable_coe hB
    · exact fun n => (measurable_const.mul ((iterKernel P' n).measurable_coe hB)).aemeasurable
    · exact Measurable.tsum fun n => measurable_const.mul ((iterKernel P' n).measurable_coe hB)
  have rootSq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have integr (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B)
      (ν : Measure S) [IsFiniteMeasure ν] : Integrable g ν :=
    Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
  have mean (g : S → ℝ) (B : ℝ) (hb : ∀ x, |g x| ≤ B)
      (ν : Measure S) [IsProbabilityMeasure ν] : |∫ x, g x ∂ν| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := g) (Filter.Eventually.of_forall hb)
  have compInt (T : Kernel S S) [IsMarkovKernel T] (ν : Measure S) [IsProbabilityMeasure ν]
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      (∫ x, g x ∂(T ∘ₘ ν)) = ∫ s, ∫ x, g x ∂T s ∂ν := by
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · rfl
    · exact integr g hg B hb _
  have joint (ν : Measure S) [IsProbabilityMeasure ν] (hν : chiSqTrans ν pi piref ≠ ∞)
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      ‖(∫ x, g x ∂(P' ∘ₘ ν)) - ∫ x, g x ∂(P ∘ₘ ν)‖ₑ ≤
        chiSqTrans ν pi piref ^ (1/2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(P ∘ₘ ν)) ^ (1/2 : ℝ) := by
    let v := fun x => ENNReal.ofReal (g x ^ 2)
    have hv : Measurable v := (hg.pow_const 2).ennreal_ofReal
    let a := fun x => chiSq (pi x) (piref x)
    let b := fun x => ∫⁻ y, v y ∂P x
    have ha : Measurable a := hm
    have hm : Measurable b := hv.lintegral_kernel
    have ki (T : Kernel S S) [IsMarkovKernel T] : Integrable (fun x => ∫ y, g y ∂T x) ν :=
      integr _ hg.stronglyMeasurable.integral_kernel.measurable B (fun x => mean _ _ hb _) _
    rw [compInt P' ν g hg B hb, compInt P ν g hg B hb, ← integral_sub (ki P') (ki P)]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono_ae (g := fun x => a x ^ (1/2 : ℝ) * b x ^ (1/2 : ℝ)) ?_) ?_)
    · filter_upwards [ae_lt_top ha hν] with x hx

      have hac : pi x ≪ piref x := by
        by_contra h
        simp [a, chiSq, h] at hx
      let t (b : A) := ∫ y, g y ∂Mstar (x,b)
      have mt : Measurable t :=
        (hg.stronglyMeasurable.integral_kernel (κ := Mstar)).measurable.comp measurable_prodMk_left
      have step (p : Kernel S A) [IsMarkovKernel p] :
          (∫ y, g y ∂stateKernel p Mstar x) = ∫ b, t b ∂p x := by
        unfold stateKernel
        rw [Kernel.snd_apply, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
          ProbabilityTheory.integral_compProd]
        exact Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun z => hb z.2)
      change ‖(∫ y, g y ∂stateKernel pi Mstar x) - ∫ y, g y ∂stateKernel piref Mstar x‖ₑ ≤ _
      rw [step, step]
      refine (rowBound _ _ hac t mt B (fun b => mean _ _ hb _)).trans (mul_le_mul_right
        (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
      change _ ≤ ∫⁻ y, v y ∂(Kernel.snd (piref ⊗ₖ Mstar) x)
      rw [Kernel.lintegral_snd _ _ hv, Kernel.lintegral_compProd piref Mstar x (f := fun z => v z.2) (hv.comp measurable_snd)]
      apply lintegral_mono
      intro b
      have hc := cs (Mstar (x,b)) (fun y => ‖g y‖ₑ) (fun _ => 1) hg.enorm measurable_const
      simp only [mul_one, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow, square] at hc
      have hh := (enorm_integral_le_lintegral_enorm (μ := Mstar (x,b)) g).trans hc
      simpa only [square, rootSq] using pow_le_pow_left' hh 2
    · change (∫⁻ x, a x ^ (1/2 : ℝ) * b x ^ (1/2 : ℝ) ∂ν) ≤ _
      rw [show (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂(P ∘ₘ ν)) = ∫⁻ x, b x ∂ν from
        Measure.lintegral_bind P.aemeasurable hv.aemeasurable]
      simpa only [rootSq, chiSqTrans, a] using cs ν _ _ (ha.pow_const (1/2 : ℝ)) (hm.pow_const (1/2 : ℝ))
  have mix (ν η : Measure S) [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      (∫ x, g x ∂(ENNReal.ofReal (1-γ) • ν + ENNReal.ofReal γ • η)) =
        (1-γ) * (∫ x, g x ∂ν) + γ * ∫ x, g x ∂η := by
    rw [integral_add_measure ((integr g hg B hb ν).smul_measure ENNReal.ofReal_ne_top)
      ((integr g hg B hb η).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le), ENNReal.toReal_ofReal hγ0]
    rfl
  have resolvent (η : Measure S) [IsProbabilityMeasure η] (g : S → ℝ) (hg : Measurable g)
      (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      (∫ x, g x ∂discOcc γ P' η) - (∫ x, g x ∂discOcc γ P η) =
        (γ / (1-γ)) * ((∫ x, g x ∂(W ∘ₘ (P' ∘ₘ discOcc γ P η))) -
          ∫ x, g x ∂(W ∘ₘ (P ∘ₘ discOcc γ P η))) := by
    let ρ := discOcc γ P η
    haveI : IsProbabilityMeasure ρ := hprob P η
    have e := congrArg (fun m : Measure S => W ∘ₘ m) (balance P η)
    change W ∘ₘ ρ = _ at e
    simp only [Measure.comp_add, Measure.comp_smul] at e
    have t := congrArg (fun m : Measure S => ∫ x, g x ∂m) e
    change (∫ x, g x ∂(W ∘ₘ ρ)) = ∫ x, g x ∂(_ + _) at t
    rw [mix _ _ g hg B hb, reprW η] at t
    have u := balance P' ρ
    rw [shift, ← reprW, ← reprW] at u
    rw [u, mix _ _ g hg B hb] at t
    change _ - (∫ x, g x ∂ρ) = γ / (1-γ) * (_ - _) 
    field_simp [ne_of_gt (sub_pos.mpr hγ1)]
    linarith
  let D (η : Measure S) := ENNReal.ofReal (1-γ)⁻¹ * chiSqTrans (discOcc γ P η) pi piref ^ (1/2 : ℝ)
  let restart (η : Measure S) := P ∘ₘ discOcc γ P η
  have restartProb (η : Measure S) [IsProbabilityMeasure η] : IsProbabilityMeasure (restart η) := by
    haveI := hprob P η
    dsimp [restart]
    infer_instance
  have strong (η : Measure S) [IsProbabilityMeasure η] (hη : chiSqTrans (discOcc γ P η) pi piref ≠ ∞)
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
      ENNReal.ofReal |(∫ x, g x ∂discOcc γ P' η) - ∫ x, g x ∂discOcc γ P η| ≤
        D η * (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂discOcc γ P' (restart η)) ^ (1/2 : ℝ) := by
    let ρ := discOcc γ P η
    haveI : IsProbabilityMeasure ρ := hprob P η
    let u := fun x => ∫ y, g y ∂W x
    have hu : Measurable u := hg.stronglyMeasurable.integral_kernel.measurable
    have hj (x : S) : ENNReal.ofReal ((u x)^2) ≤ ∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂W x := by
      have hc := cs (W x) (fun y => ‖g y‖ₑ) (fun _ => 1) hg.enorm measurable_const
      simp only [mul_one, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow, square] at hc
      have hh := (enorm_integral_le_lintegral_enorm (μ := W x) g).trans hc
      simpa only [square, rootSq] using pow_le_pow_left' hh 2
    have hv := joint ρ hη u hu B (fun x => mean _ _ hb _)
    have hvar : (∫⁻ x, ENNReal.ofReal ((u x)^2) ∂(P ∘ₘ ρ)) ≤
        ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂discOcc γ P' (restart η) := by
      rw [← reprW, Measure.lintegral_bind W.aemeasurable ((hg.pow_const 2).ennreal_ofReal.aemeasurable)]
      exact lintegral_mono hj
    rw [resolvent η g hg B hb, abs_mul, ENNReal.ofReal_mul (abs_nonneg _),
      abs_of_nonneg (div_nonneg hγ0 (sub_nonneg.mpr hγ1.le)),
      compInt W _ g hg B hb, compInt W _ g hg B hb, ← Real.enorm_eq_ofReal_abs]
    unfold D
    rw [mul_assoc]
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hγ1.le (inv_nonneg.mpr (sub_nonneg.mpr hγ1.le))).trans_eq (one_mul _)
    · exact hv.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hvar (by norm_num)) _)
  have first (η : Measure S) [IsProbabilityMeasure η] (hη : chiSqTrans (discOcc γ P η) pi piref ≠ ∞)
      (g : S → ℝ) (hg : Measurable g) (B : ℝ) (hb0 : 0 ≤ B) (hb : ∀ x, |g x| ≤ B) :
      ENNReal.ofReal |(∫ x, g x ∂discOcc γ P' η) - ∫ x, g x ∂discOcc γ P η| ≤ D η * ENNReal.ofReal B := by
    haveI := restartProb η
    haveI := hprob P' (restart η)
    refine (strong η hη g hg B hb).trans (mul_le_mul_right ?_ _)
    have h : (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂discOcc γ P' (restart η)) ≤ ENNReal.ofReal (B^2) := by
      calc
        _ ≤ ∫⁻ _, ENNReal.ofReal (B^2) ∂discOcc γ P' (restart η) :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sq_le_sq' (abs_le.mp (hb x)).1 (abs_le.mp (hb x)).2)
        _ = _ := by simp
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow hb0, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num

  let η := restart μ₀
  haveI : IsProbabilityMeasure η := restartProb μ₀
  have eqβ : discOcc γ P η = beta γ μ₀ piref Mstar := reweight P μ₀
  have hf1 := (lt_of_le_of_lt hfirst ENNReal.ofReal_lt_top).ne
  have h2 : chiSqTrans (discOcc γ P η) pi piref ≤ ENNReal.ofReal δ := eqβ ▸ hsecond
  have hf2 := (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top).ne
  letI : Nonempty S := nonempty_of_isProbabilityMeasure μ₀
  have hT : 0 ≤ T := (abs_nonneg (G (Classical.arbitrary S))).trans (eb _)
  have hb (x : S) : |G x ^ 2| ≤ T^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (eb x)).1 (abs_le.mp (eb x)).2
  let m (U : Kernel S S) := ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂discOcc γ U η
  let I (U : Kernel S S) := ∫ x, G x ^ 2 ∂discOcc γ U η
  have hI (U : Kernel S S) : 0 ≤ I U := integral_nonneg fun x => sq_nonneg _
  have eqI (U : Kernel S S) [IsMarkovKernel U] : ENNReal.ofReal (I U) = m U := by
    haveI := hprob U η
    exact ofReal_integral_eq_lintegral_ofReal (integr _ (gm.pow_const 2) _ hb _) (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hh := first η hf2 (fun x => G x^2) (gm.pow_const 2) (T^2) (sq_nonneg _) hb
  have hshift : ENNReal.ofReal |(∫ x, G x ∂ρ) - ∫ x, G x ∂discOcc γ P μ₀| ≤
      D μ₀ * m P ^ (1/2 : ℝ) + D μ₀ * D η ^ (1/2 : ℝ) * ENNReal.ofReal T := by
    have hm : m P' ≤ m P + D η * ENNReal.ofReal (T^2) := by
      rw [← eqI, ← eqI]
      calc
        _ ≤ ENNReal.ofReal (I P + |I P' - I P|) := ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (I P' - I P)])
        _ = _ + ENNReal.ofReal |I P' - I P| := ENNReal.ofReal_add (hI _) (abs_nonneg _)
        _ ≤ _ := add_le_add_right hh _
    refine (strong μ₀ hf1 G gm T eb).trans ?_
    change D μ₀ * m P' ^ (1/2 : ℝ) ≤ _
    rw [mul_assoc (D μ₀) (D η ^ (1/2 : ℝ)), ← mul_add]
    apply mul_le_mul_right
    refine (ENNReal.rpow_le_rpow hm (by norm_num)).trans ((ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_pow hT, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    norm_num
  let r := (1-γ)⁻¹
  have hr0 : 0 < r := inv_pos.mpr (sub_pos.mpr hγ1)
  let d := r * δ ^ (1/2 : ℝ)
  have hd0 : 0 ≤ d := mul_nonneg hr0.le (Real.rpow_nonneg hδ _)
  have dBound (ν : Measure S) (h : chiSqTrans (discOcc γ P ν) pi piref ≤ ENNReal.ofReal δ) :
      D ν ≤ ENNReal.ofReal d := by
    rw [show ENNReal.ofReal d = ENNReal.ofReal r * (ENNReal.ofReal δ) ^ (1/2 : ℝ) by
      dsimp only [d]
      rw [ENNReal.ofReal_mul hr0.le, ENNReal.ofReal_rpow_of_nonneg hδ (by norm_num : (0:ℝ) ≤ 1/2)]]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow h (by norm_num)) _
  have moment : I P = epsTwo γ R μ₀ Mstar piref pi Mhat := by
    dsimp only [I, epsTwo, G]
    rw [eqβ]
  let err := d * (I P) ^ (1/2 : ℝ) + d * d ^ (1/2 : ℝ) * T
  have err0 : 0 ≤ err := by dsimp [err]; positivity
  have bound : |(∫ x, G x ∂ρ) - ∫ x, G x ∂discOcc γ P μ₀| ≤ err := by
    apply (ENNReal.ofReal_le_ofReal_iff err0).mp
    apply hshift.trans
    simp only [err, ENNReal.ofReal_add (by positivity : 0 ≤ d * (I P) ^ (1/2 : ℝ)) (by positivity : 0 ≤ d * d ^ (1/2 : ℝ) * T),
      ENNReal.ofReal_mul hd0, ENNReal.ofReal_mul (by positivity : 0 ≤ d * d ^ (1/2 : ℝ)),
      ← ENNReal.ofReal_rpow_of_nonneg (hI P) (by norm_num : (0:ℝ) ≤ 1/2),
      ← ENNReal.ofReal_rpow_of_nonneg hd0 (by norm_num : (0:ℝ) ≤ 1/2), eqI]
    exact add_le_add (mul_le_mul_left (dBound _ hfirst) _) (mul_le_mul_left
      (mul_le_mul' (dBound _ hfirst) (ENNReal.rpow_le_rpow (dBound _ h2) (by norm_num : (0:ℝ) ≤ 1/2))) _)
  have base : |∫ x, G x ∂discOcc γ P μ₀| ≤ epsOne γ R μ₀ Mstar piref pi Mhat :=
    abs_integral_le_integral_abs
  have mean_le : (∫ x, G x ∂ρ) ≤ epsOne γ R μ₀ Mstar piref pi Mhat + err := by
    linarith [(abs_le.mp bound).2, (abs_le.mp base).2]
  have hk : kappa γ ≤ r := by
    simpa [kappa, div_eq_mul_inv, r] using mul_le_mul_of_nonneg_right hγ1.le hr0.le
  have he1 : 0 ≤ epsOne γ R μ₀ Mstar piref pi Mhat := integral_nonneg fun _ => abs_nonneg _
  have main := (mul_le_mul_of_nonneg_left mean_le hκ).trans
    (mul_le_mul_of_nonneg_right hk (add_nonneg he1 err0))
  rw [← tel] at main
  have coef : r * (d * d ^ (1/2 : ℝ)) = ((1-γ) ^ (5/2 : ℝ))⁻¹ * δ ^ (3/4 : ℝ) := by
    dsimp only [d]
    rw [Real.mul_rpow hr0.le (Real.rpow_nonneg hδ _), ← Real.rpow_mul hδ]
    calc
      _ = (r^2 * r ^ (1/2 : ℝ)) * (δ ^ (1/2 : ℝ) * δ ^ ((1/2 : ℝ)*(1/2 : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_two r, ← Real.rpow_add hr0, ← Real.rpow_add_of_nonneg hδ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ (1/2)*(1/2))]
        norm_num
        dsimp only [r]
        rw [Real.inv_rpow (sub_nonneg.mpr hγ1.le)]
        exact Or.inl rfl
  have expand : r * (epsOne γ R μ₀ Mstar piref pi Mhat + err) =
      r * epsOne γ R μ₀ Mstar piref pi Mhat + ((1-γ)^2)⁻¹ * Real.sqrt δ *
        Real.sqrt (epsTwo γ R μ₀ Mstar piref pi Mhat) +
        ((1-γ) ^ (5/2 : ℝ))⁻¹ * δ ^ (3/4 : ℝ) * T := by
    simp only [err, mul_add, ← mul_assoc]
    rw [show r * d * d ^ (1/2 : ℝ) = _ from (mul_assoc ..).trans coef, moment]
    dsimp only [d]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← inv_pow]
    dsimp only [r]
    ring
  rw [expand] at main
  linarith only [main]

end MBRLGuarantees
