-- Prove2me | solution 1 for CVQKD.Energy.integral_weighted_high_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:18:42.5872+00:00
-- url     : https://prove2.me/submissions/6d2d8c46-bb3b-4496-b5f1-fb282bc3e0ee

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_18.hex_44.Thm_CVQKD_Energy_AcceptanceBallBound_unit
import Theorems.hex_cf.hex_23.Thm_CVQKD_Energy_integrable_opticalDensity_trace
import Theorems.hex_50.hex_66.Thm_CVQKD_Energy_lintegral_ball_highOpticalDensity_le
import Theorems.hex_26.hex_3e.Thm_CVQKD_Energy_measurableSet_amplitudeBall

noncomputable section

section
/-! Accepted masses for an arbitrary measurable weight bounded by the observed
ball. No invariance assumption is needed. The high mass uses the actual
retained optical estimate; the input trace is preserved in the bound. -/

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M : Type*} [Fintype M]

variable [DecidableEq M] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [SeparableSpace E] in
private theorem integral_weightedDensity_trace_eq (a : Amplitudes M → ℝ)
    (T : HermitianTC (EveSpace (Occupation M) E)) :
    (∫ α, realTrace (weightedDensity M a T α)) =
      ∫ α, a α * realTrace (opticalDensity T α) ∂opticalMeasure M := by
  rw [opticalMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with α
  change realTrace ((a α * (Real.pi ^ Fintype.card M)⁻¹) • opticalDensity T α) = _
  rw [map_smul, smul_eq_mul]
  ring

private theorem integral_weightedDensity_trace_le_ball {a : Amplitudes M → ℝ}
    (ha : Measurable a) {R : ℝ} (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫ α, realTrace (weightedDensity M a T α)) ≤
      ∫ α in amplitudeBall M R, realTrace (opticalDensity T α) ∂opticalMeasure M := by
  rw [integral_weightedDensity_trace_eq, ← integral_indicator (measurableSet_amplitudeBall R)]
  have hm : AEStronglyMeasurable (fun α => a α * realTrace (opticalDensity T α))
      (opticalMeasure M) := ha.aestronglyMeasurable.mul
        ((traceCLM (H := E)).continuous.comp (continuous_opticalDensity T)).aestronglyMeasurable
  have hi : Integrable (fun α => a α * realTrace (opticalDensity T α)) (opticalMeasure M) := by
    apply (integrable_opticalDensity_trace hT).mono' hm
    filter_upwards with α
    rw [Real.norm_of_nonneg (mul_nonneg (hb α).1 (opticalDensity_positive hT α).trace_nonneg)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb.unit α).2
      (opticalDensity_positive hT α).trace_nonneg
  apply integral_mono hi ((integrable_opticalDensity_trace hT).indicator (measurableSet_amplitudeBall R))
  intro α
  have hh := mul_le_mul_of_nonneg_right (hb α).2 (opticalDensity_positive hT α).trace_nonneg
  by_cases h : α ∈ amplitudeBall M R
  · simpa only [Set.indicator_of_mem h, one_mul] using hh
  · simpa only [Set.indicator_of_notMem h, zero_mul] using hh

variable [Nonempty M]

private theorem integral_ball_highOpticalDensity_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫ α in amplitudeBall M R,
      realTrace (opticalDensity (sandwichMap (1 - evePhotonCutoff K) T) α) ∂opticalMeasure M) ≤
      photonBallTail (Fintype.card M) (K + 1) R * realTrace T := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (photonBallTail_nonneg _ _ _) hT.trace_nonneg)).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_opticalDensity_trace (sandwichMap_positive _ hT)).integrableOn
    (Eventually.of_forall (fun α => (opticalDensity_positive (sandwichMap_positive _ hT) α).trace_nonneg)),
    ENNReal.ofReal_mul (photonBallTail_nonneg _ _ _)]
  exact lintegral_ball_highOpticalDensity_le K hR hT
end CVQKD.Energy
end

/-! Accepted masses for an arbitrary measurable weight bounded by the observed
ball. No invariance assumption is needed. The high mass uses the actual
retained optical estimate; the input trace is preserved in the bound. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M : Type*} [Fintype M]
variable [DecidableEq M] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
variable [Nonempty M]

theorem solution (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {a : Amplitudes M → ℝ} (ha : Measurable a) (hb : AcceptanceBallBound M R a)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫ α, realTrace (weightedDensity M a (sandwichMap (1 - evePhotonCutoff K) T) α)) ≤
      photonBallTail (Fintype.card M) (K + 1) R * realTrace T :=
  (integral_weightedDensity_trace_le_ball ha hb (sandwichMap_positive _ hT)).trans
    (integral_ball_highOpticalDensity_le K hR hT)
