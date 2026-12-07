-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_2_i
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-06T19:16:47.156294+00:00
-- url     : https://prove2.me/submissions/aca18e62-49fd-4e06-8d9c-75da91c11a0b

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Probability.Distributions.Exponential

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning IsZeroScaleFunction)

/- The zero mechanism (as in the banked Bridges refutations of parts ii/iii). -/
private def zeroMechanism : Mechanism.Parameters where
  killing := 0
  drift := 0
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem zeroPsi (θ : Time) : Mechanism.psi zeroMechanism θ = 0 := by
  simp [Mechanism.psi, zeroMechanism]

instance : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)

private theorem zeroSlope : HasRightSlope (Mechanism.psi zeroMechanism) (0 : EReal) := by
  simpa [HasRightSlope, zeroPsi] using
    (tendsto_const_nhds : Tendsto (fun _ : Time => (0 : EReal))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0))

/- The product-space flat driver: path reads the first coordinate (Dirac),
   the second coordinate carries an independent Exp(1) killing clock. -/
private noncomputable def pflat : Levy.PositiveJumpPaths (ℝ × ℝ) where
  path _ ω := ω.1
  leftLimit _ ω := ω.1
  law x := (Measure.dirac x).prod (ProbabilityTheory.expMeasure 1)
  probability _ := inferInstance
  coordinate_measurable _ := measurable_fst
  initial x := by
    have hset : {ω : ℝ × ℝ | ω.1 = x} = {x} ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨a, b⟩
      simp
    rw [hset, MeasureTheory.Measure.prod_prod]
    simp
  left_limit_correct _ _ _ := tendsto_const_nhds
  no_negative_jump _ _ _ := le_rfl

private theorem ae_fst_eq (x : ℝ) :
    ∀ᵐ ω ∂((Measure.dirac x).prod (ProbabilityTheory.expMeasure 1)), ω.1 = x := by
  rw [MeasureTheory.ae_iff]
  have hset : {ω : ℝ × ℝ | ¬ ω.1 = x} = {x}ᶜ ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨a, b⟩
    simp
  rw [hset, MeasureTheory.Measure.prod_prod]
  simp

private theorem pflatLaw : Levy.HasLevyLaw pflat := by
  refine ⟨fun _ _ => tendsto_const_nhds, ?_, ?_⟩
  · intro x s t
    have h : (fun ω : ℝ × ℝ => pflat.path (s + t) ω - pflat.path s ω) = fun _ => (0 : ℝ) := by
      funext ⟨a, b⟩
      exact sub_self a
    have h2 : (fun ω : ℝ × ℝ => pflat.path t ω) = Prod.fst :=
      funext fun ⟨a, b⟩ => rfl
    rw [h, h2]
    have e1 : pflat.law x = (Measure.dirac x).prod (ProbabilityTheory.expMeasure 1) := rfl
    have e2 : pflat.law 0 = (Measure.dirac 0).prod (ProbabilityTheory.expMeasure 1) := rfl
    rw [e1, e2, MeasureTheory.Measure.map_const, MeasureTheory.Measure.map_fst_prod]
    simp
  · intro x s t
    have h : (fun ω : ℝ × ℝ => pflat.path (s + t) ω - pflat.path s ω) = fun _ => (0 : ℝ) := by
      funext ⟨a, b⟩
      exact sub_self a
    rw [h, MeasurableSpace.comap_const]
    letI : IsProbabilityMeasure (pflat.law x) := pflat.probability x
    exact indep_bot_right _

private theorem pflatExponent :
    HasKilledLaplaceExponent pflat (fun _ => (⊤ : Mass)) zeroMechanism := by
  intro x t θ
  letI : IsProbabilityMeasure (pflat.law x) := pflat.probability x
  have h1 : ∀ᵐ ω ∂(pflat.law x),
      (if (t : Mass) < (⊤ : Mass) then
        ENNReal.ofReal (Real.exp (-((θ : ℝ) * (pflat.path t ω - x)))) else (0 : Mass)) = 1 := by
    filter_upwards [ae_fst_eq x] with ω hω
    have ht : (t : Mass) < (⊤ : Mass) := ENNReal.coe_lt_top
    show (if (t : Mass) < (⊤ : Mass) then
      ENNReal.ofReal (Real.exp (-((θ : ℝ) * (ω.1 - x)))) else (0 : Mass)) = 1
    rw [if_pos ht, hω]
    simp
  rw [lintegral_congr_ae h1, lintegral_one, measure_univ, zeroPsi]
  simp

private noncomputable def pflatCandidate : Conditioning.CandidateLaw (ℝ × ℝ) where
  original := (Measure.dirac 1).prod (ProbabilityTheory.expMeasure 1)
  tilted := (Measure.dirac 1).prod (ProbabilityTheory.expMeasure 1)
  original_probability := inferInstance
  filtration t := MeasurableSpace.comap
    (fun ω : ℝ × ℝ => fun s : {r : Time // r ≤ t} => pflat.path s.1 ω) inferInstance
  filtration_increases := by
    intro s t hst
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun (u : {r : Time // r ≤ t} → ℝ) (v : {r : Time // r ≤ s}) =>
        u ⟨v.1, le_trans v.2 hst⟩)
    · exact measurable_pi_lambda _ (fun v => measurable_pi_apply _)
    · funext ω v
      rfl

private theorem pflatConditioning : IsLevyConditioning pflat 1 pflatCandidate := by
  refine ⟨rfl, fun t => rfl, ?_⟩
  intro t A _ _
  have h1 : ∀ᵐ ω ∂((pflat.law 1).restrict A),
      (if (t : Mass) < Levy.firstStrictNegative pflat.path ω then
        ENNReal.ofReal (pflat.path t ω / (1 : ℝ)) else (0 : Mass)) = 1 := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae (ae_fst_eq 1)] with ω hω
    have hneg : Levy.firstStrictNegative pflat.path ω = ⊤ := by
      have : {s : Killing.Lifetime | s ≠ ⊤ ∧ pflat.path s.toNNReal ω < 0} = ∅ := by
        ext s
        simp [pflat, hω]
      simp [Levy.firstStrictNegative, this]
    rw [hneg, if_pos ENNReal.coe_lt_top]
    show ENNReal.ofReal (ω.1 / (1 : ℝ)) = 1
    rw [hω]
    simp
  have h2 : (∫⁻ ω in A,
      (if (t : Mass) < Levy.firstStrictNegative pflat.path ω then
        ENNReal.ofReal (pflat.path t ω / (1 : ℝ)) else (0 : Mass)) ∂ pflat.law 1)
      = pflat.law 1 A := by
    rw [show (∫⁻ ω in A,
        (if (t : Mass) < Levy.firstStrictNegative pflat.path ω then
          ENNReal.ofReal (pflat.path t ω / (1 : ℝ)) else (0 : Mass)) ∂ pflat.law 1)
        = ∫⁻ ω, (if (t : Mass) < Levy.firstStrictNegative pflat.path ω then
          ENNReal.ofReal (pflat.path t ω / (1 : ℝ)) else (0 : Mass))
          ∂((pflat.law 1).restrict A) from rfl,
      MeasureTheory.lintegral_congr_ae h1, MeasureTheory.lintegral_one,
      Measure.restrict_apply_univ]
  simp only [NNReal.coe_one]
  rw [h2]
  rfl

private def pkill : ℝ × ℝ → Mass := fun ω => ENNReal.ofReal ω.2

private theorem pkill_survival :
    Killing.HasExponentialKilling (pflat.law (1 : ℝ)) pkill 1 := by
  intro t
  have ht : (t : Killing.Lifetime) = ENNReal.ofReal (t : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hset : {ω : ℝ × ℝ | (t : Killing.Lifetime) < pkill ω}
      = (Set.univ : Set ℝ) ×ˢ Set.Ioi (t : ℝ) := by
    ext ⟨a, b⟩
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and, pkill]
    rw [ht, ENNReal.ofReal_lt_ofReal_iff']
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, lt_of_le_of_lt t.2 h⟩
  have e1 : pflat.law 1 = (Measure.dirac 1).prod (ProbabilityTheory.expMeasure 1) := rfl
  rw [hset, e1, MeasureTheory.Measure.prod_prod]
  simp only [measure_univ, one_mul]
  have hIic : ProbabilityTheory.expMeasure 1 (Set.Iic (t : ℝ))
      = ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) := by
    have h := ProbabilityTheory.cdf_expMeasure_eq (show (0:ℝ) < 1 by norm_num) (t : ℝ)
    simp only [show (0:ℝ) ≤ (t:ℝ) from t.2, if_true, one_mul] at h
    rw [ProbabilityTheory.cdf_eq_real] at h
    -- h : (expMeasure 1).real (Iic ↑t) = 1 - exp (-↑t), and μ.real s = (μ s).toReal
    have h2 : (ProbabilityTheory.expMeasure 1 (Set.Iic (t : ℝ))).toReal
        = 1 - Real.exp (-(t : ℝ)) := h
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h2]
  have hcompl : ProbabilityTheory.expMeasure 1 (Set.Ioi (t : ℝ))
      = 1 - ProbabilityTheory.expMeasure 1 (Set.Iic (t : ℝ)) := by
    rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_univ]
  rw [hcompl, hIic]
  have hnn : (0:ℝ) ≤ 1 - Real.exp (-(t : ℝ)) := by
    have hexp : Real.exp (-(t : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simp
    linarith
  have hsub : (1:ℝ) - (1 - Real.exp (-(t : ℝ))) = Real.exp (-(t : ℝ)) := by
    ring
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from (ENNReal.ofReal_one).symm,
    ← ENNReal.ofReal_sub (1:ℝ) hnn, hsub]
  simp

private theorem pIndepKill : IndependentKilling pflat pkill := by
  intro x
  have h := ProbabilityTheory.indepFun_prod
    (μ := Measure.dirac x) (ν := ProbabilityTheory.expMeasure 1)
    (X := fun a : ℝ => (fun _ : Time => a)) (Y := ENNReal.ofReal)
    (measurable_pi_lambda _ fun _ => measurable_id) ENNReal.measurable_ofReal
  exact h.symm

/- The bump test function: continuous, compactly supported, f 1 = 1. -/
private def fbump : Time → Time :=
  fun t => Real.toNNReal (1 - ((t : ℝ) - 1) ^ 2)

private theorem fbump_one : fbump 1 = 1 := by
  simp [fbump]

private theorem cont_toNNReal : Continuous Real.toNNReal :=
  Continuous.subtype_mk (continuous_id.max continuous_const) _

private theorem fbump_cont : Continuous fbump := by
  unfold fbump
  exact cont_toNNReal.comp
    (continuous_const.sub ((NNReal.continuous_coe.sub continuous_const).pow 2))

private theorem fbump_supp : HasCompactSupport fbump := by
  have hIcc : IsCompact (Set.Icc (0 : Time) (2 : Time)) := isCompact_Icc
  refine hIcc.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_Icc)
  intro t ht
  have hne : fbump t ≠ 0 := ht
  have hpos : (0:ℝ) < 1 - ((t:ℝ) - 1) ^ 2 := by
    by_contra h
    push_neg at h
    exact hne (Real.toNNReal_of_nonpos h)
  have habs : |(t:ℝ) - 1| < 1 := by
    have hsq : ((t:ℝ) - 1) ^ 2 < 1 ^ 2 := by
      have : ((t:ℝ) - 1) ^ 2 < 1 := by linarith
      simpa using this
    exact abs_lt_of_sq_lt_sq hsq (by norm_num)
  have ht2 : (t:ℝ) < 2 := by
    have h := abs_lt.mp habs
    linarith
  exact ⟨t.2, by exact_mod_cast ht2.le⟩

theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certExercise10_2_i := by
  intro h
  have H := h (ℝ × ℝ) inferInstance pflat zeroMechanism pflatLaw pflatExponent rfl
    ⟨0, zeroSlope, le_rfl⟩ 1 1 zero_lt_one zero_lt_one pflatCandidate pkill fbump
    pflatConditioning pkill_survival pIndepKill fbump_cont fbump_supp
  -- The right-hand prefactor vanishes: psi = 0 has no exceedance of q = 1,
  -- so its right inverse is top, whose toReal is 0.
  have hri : Progeny.rightInverse (Mechanism.psi zeroMechanism) (1 : Time) = ⊤ := by
    rw [Progeny.rightInverse_positive _ _ (by norm_num : (1 : Time) ≠ 0)]
    have hset : {θ : Time | ((1 : Time) : ℝ) ≤ Mechanism.psi zeroMechanism θ} = ∅ := by
      ext θ
      simp [zeroPsi]
    rw [hset, Set.image_empty, sInf_empty]
  have hpre : ENNReal.ofReal
      ((Progeny.rightInverse (Mechanism.psi zeroMechanism) (1 : Time)).toReal /
        (((1 : Time) : ℝ) * ((1 : Time) : ℝ))) = 0 := by
    rw [hri]
    simp
  rw [hpre, zero_mul] at H
  -- The left side equals 1: the tilted law is the Dirac at path value 1,
  -- the bump is 1 there, and the exponential integral is 1.
  have hinner : ∀ t : ℝ, (∫⁻ ω, (fbump (Real.toNNReal (pflat.path (Real.toNNReal t) ω)) : Mass)
      ∂ pflatCandidate.tilted) = 1 := by
    intro t
    haveI : IsProbabilityMeasure pflatCandidate.tilted := pflat.probability 1
    have h1 : ∀ᵐ ω ∂(pflatCandidate.tilted),
        (fbump (Real.toNNReal (pflat.path (Real.toNNReal t) ω)) : Mass) = 1 := by
      show ∀ᵐ ω ∂((Measure.dirac 1).prod (ProbabilityTheory.expMeasure 1)), _
      filter_upwards [ae_fst_eq 1] with ω hω
      have : pflat.path (Real.toNNReal t) ω = 1 := hω
      rw [this]
      simp [fbump_one]
    rw [lintegral_congr_ae h1, lintegral_one, measure_univ]
  have hInt : (∫⁻ t in Set.Ici (0:ℝ), ENNReal.ofReal (Real.exp (-t)) ∂volume) = 1 := by
    have h1 : ∀ t ∈ Set.Ici (0:ℝ), ENNReal.ofReal (Real.exp (-t))
        = ProbabilityTheory.exponentialPDF 1 t := by
      intro t ht
      rw [ProbabilityTheory.exponentialPDF_of_nonneg ht]
      simp
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ici h1]
    have h3 : (∫⁻ t in (Set.Ici (0:ℝ))ᶜ, ProbabilityTheory.exponentialPDF 1 t ∂volume) = 0 := by
      rw [Set.compl_Ici]
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Iio
        (fun t ht => ProbabilityTheory.exponentialPDF_of_neg ht)]
      simp
    have hsplit : (∫⁻ t in Set.Ici (0:ℝ), ProbabilityTheory.exponentialPDF 1 t ∂volume)
        + (∫⁻ t in (Set.Ici (0:ℝ))ᶜ, ProbabilityTheory.exponentialPDF 1 t ∂volume)
        = ∫⁻ t, ProbabilityTheory.exponentialPDF 1 t ∂volume :=
      MeasureTheory.lintegral_add_compl _ measurableSet_Ici
    rw [h3, add_zero] at hsplit
    rw [hsplit, ProbabilityTheory.lintegral_exponentialPDF_eq_one (by norm_num : (0:ℝ) < 1)]
  simp only [hinner, mul_one, NNReal.coe_one, one_mul] at H
  rw [hInt] at H
  exact one_ne_zero H
