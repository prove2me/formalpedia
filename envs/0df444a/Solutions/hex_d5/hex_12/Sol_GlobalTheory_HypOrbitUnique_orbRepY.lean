-- Prove2me | solution 1 for GlobalTheory.HypOrbitUnique.orbRepY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:38:17.048516+00:00
-- url     : https://prove2.me/submissions/0f62d735-8f12-4c00-a74c-f5d331b04e93

import Mathlib
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_76.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_ConstTop
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_e0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HyperboloidInvariantMeasureOrbitRepresentation
import Theorems.hex_20.hex_e7.Thm_GlobalTheory_HypOrbitUnique_fubini_identity
import Theorems.hex_2e.hex_34.Thm_GlobalTheory_HypOrbitUnique_continuous_act
import Theorems.hex_af.hex_fc.Thm_GlobalTheory_HypOrbitUnique_act_mul
import Theorems.hex_31.hex_6e.Thm_GlobalTheory_HypOrbitUnique_act_one
import Theorems.hex_ae.hex_18.Thm_GlobalTheory_HypOrbitUnique_act_pt
import Theorems.hex_49.hex_95.Thm_GlobalTheory_HypOrbitUnique_act_trans
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_HypOrbitUnique_inc_closedEmbedding
import Theorems.hex_d2.hex_7b.Thm_GlobalTheory_HypOrbitUnique_orbit_proper
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_HypOrbitUnique_pull_right
import Theorems.hex_93.hex_10.Thm_GlobalTheory_HypOrbitUnique_pull_compact
import Theorems.hex_37.hex_89.Thm_PI_RhsWLim_W_HU_inc_memb
import Theorems.hex_43.hex_fc.Thm_PI_RhsWLim_W_HU_map_pull
import Theorems.hex_ca.hex_8a.Thm_PI_RhsWLim_W_HU_pull_left
import Theorems.hex_80.hex_54.Thm_PI_RhsWLim_W_HU_pull_sigmaFinite
import Theorems.hex_b2.hex_8c.Thm_PI_RhsWLim_W_continuous_opOrb
import Theorems.hex_46.hex_dd.Thm_PI_RhsWLim_W_unimodW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.HypOrbitUnique
open PI.RhsWLim PI.RhsWLim.W PI.RhsWLim.W.HU PI.RhsWLim.W.MB
variable {k r : ℕ}
namespace GlobalTheory.HypOrbitUnique
theorem _root_.solution : OrbRepY := by
  intro k r T' hk hT νg hG Q hQ hS hC
  by_cases hQ0 : Q = 0
  · exact ⟨0, ENNReal.zero_ne_top, by rw [hQ0, zero_smul]⟩
  haveI : IsFiniteMeasureOnCompacts Q := ⟨fun C h => hC C h⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, Q (Metric.closedBall 0 R) ≠ 0 := by
    by_contra h
    push Not at h
    apply hQ0
    rw [← Measure.measure_univ_eq_zero, ← Metric.iUnion_closedBall_nat (0 : (Fin k → ℂ) × ℂ)]
    exact measure_iUnion_null h
  set C : Set ((Fin k → ℂ) × ℂ) := Metric.closedBall 0 R with hCdef
  have hCm : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have hRt : Q C ≠ ⊤ := (hC C (isCompact_closedBall _ _)).ne
  have hU := unimodW k r νg hk hG
  have hfin := fun K => pull_compact νg hG (K := K)
  obtain ⟨⟨hσ, hne, hc, hl⟩, -⟩ := hG
  haveI := pull_sigmaFinite νg
  haveI := pull_left νg hl
  haveI := pull_right νg hc hU
  have hom := (continuous_opOrb (k := k) (r := r) T').measurable
  have htr : ∀ᵐ x ∂Q, ∃ g : Gp k r, act g (pt k T') = x := by
    have : ∀ᵐ x ∂Q, x ∈ hypS k T' := hS
    exact this.mono fun x hx => act_trans hT hx
  set b := ∫⁻ g : Gp k r, C.indicator 1 (act g⁻¹ (pt k T')) ∂(pull νg) with hb
  have key : ∀ E, MeasurableSet E → νg.map (opOrb k r T') E * Q C = Q E * b := by
    intro E hE
    have h := fubini_identity act continuous_act.measurable act_mul act_one (pull νg) Q
      (fun g => hQ _ (inc_mem g)) (pt k T') htr (measurable_one.indicator hE) (measurable_one.indicator hCm)
    rw [lintegral_indicator_one hE, lintegral_indicator_one hCm] at h
    rw [← h]
    congr 1
    rw [← lintegral_indicator_one hE, ← map_pull νg hc, lintegral_map (measurable_one.indicator hE) hom,
      inc_memb.lintegral_map, map_pull νg hc]
    simp_rw [act_pt]
  have hbt : b ≠ ⊤ := by
    obtain ⟨K, hK, hKm⟩ := orbit_proper (k := k) (r := r) hT R
    haveI : T2Space (Gp k r) := inc_closedEmbedding.isEmbedding.t2Space
    refine ne_top_of_le_ne_top (hfin K⁻¹ hK.inv) ?_
    rw [← lintegral_indicator_one hK.inv.measurableSet]
    refine lintegral_mono fun g => ?_
    by_cases hg : act g⁻¹ (pt k T') ∈ C
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_inv.2 (hKm _ hg))]
      rfl
    · rw [Set.indicator_of_notMem hg]; exact zero_le
  have hb0 : b ≠ 0 := by
    intro h0
    have h := key Set.univ MeasurableSet.univ
    rw [h0, mul_zero, Measure.map_apply hom MeasurableSet.univ, Set.preimage_univ] at h
    rcases mul_eq_zero.1 h with h | h
    · exact hne (Measure.measure_univ_eq_zero.1 h)
    · exact hR h
  refine ⟨Q C / b, (ENNReal.div_lt_top hRt hb0).ne, ?_⟩
  ext E hE
  rw [Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_right_comm, mul_comm (Q C), key E hE, mul_assoc,
    ENNReal.mul_inv_cancel hb0 hbt, mul_one]
end GlobalTheory.HypOrbitUnique
