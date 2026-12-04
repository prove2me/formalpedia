-- Prove2me | solution 1 for GlobalTheory.GaugeSubExists.exists_isGaugeSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:36:12.822925+00:00
-- url     : https://prove2.me/submissions/56b1c03d-ae14-4def-b413-cf01a1077184

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
import Theorems.hex_ee.hex_9f.Thm_GlobalTheory_GaugeSubExists_isClosed_algSub
import Theorems.hex_44.hex_a8.Thm_GlobalTheory_GaugeSubExists_finrank_eq
import Theorems.hex_2d.hex_79.Thm_GlobalTheory_GaugeSubExists_exists_limit
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7d.hex_02.Thm_GlobalTheory_GaugeConst_exists_limit
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubExists
open GlobalTheory.GaugeConst
variable {n : ℕ}
namespace GlobalTheory.GaugeSubExists
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (d : ℕ) (E : Fin d → Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) → (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) → (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) → ∃ μ : Measure (Formalism.REAL.UJ ε), SigmaFinite μ ∧ IsGaugeSub {g | uMat g - 1 ∈ A} d μ := by
  intro n ε A d E hA hE hs
  have hcl := isClosed_algSub ε A hA
  haveI : LocallyCompactSpace (algSub ε A hA) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hemb : MeasurableEmbedding (Subtype.val : algSub ε A hA → UJ ε) :=
    MeasurableEmbedding.subtype_coe hcl.measurableSet
  obtain ⟨c, hc, h⟩ := exists_limit ε A hA Measure.haar
  rw [finrank_eq ε A E hE hs] at h
  set B := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) with hBdef
  have hBt : B ≠ ⊤ := measure_ball_lt_top.ne
  have hB : 0 < B.toReal := ENNReal.toReal_pos (measure_ball_pos _ 0 one_pos).ne' hBt
  have hq : 0 < B.toReal / c := div_pos hB hc
  set ν : Measure (algSub ε A hA) := (B.toReal / c).toNNReal • Measure.haar with hν
  haveI : ν.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul _ (Real.toNNReal_pos.2 hq).ne'
  haveI : SecondCountableTopology (algSub ε A hA) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  refine ⟨ν.map Subtype.val, hemb.sigmaFinite_map, ?_, fun s hs => ?_, ?_⟩
  · rw [hemb.map_apply]
    convert measure_empty (μ := ν)
    ext g
    exact ⟨fun hg => hg g.2, False.elim⟩
  · rw [Measure.map_map (measurable_const_mul s) hemb.measurable]
    conv_rhs => rw [← map_mul_left_eq_self ν (⟨s, hs⟩ : algSub ε A hA)]
    rw [Measure.map_map hemb.measurable (measurable_const_mul _)]
    rfl
  · have h1 := ENNReal.tendsto_ofReal (h.const_mul (B.toReal / c))
    rw [div_mul_cancel₀ _ hc.ne', ENNReal.ofReal_toReal hBt] at h1
    refine h1.congr' ?_
    filter_upwards [h.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with r h2 hr
    have hr' : (0 : ℝ) < r := hr
    have h3 := (ENNReal.toReal_pos_iff.1 ((div_pos_iff_of_pos_right (pow_pos hr' d)).1 h2)).2.ne
    rw [hemb.map_apply, hν, Measure.coe_nnreal_smul_apply, ENNReal.ofReal_mul hq.le,
      ENNReal.ofReal_div_of_pos (pow_pos hr' d), ENNReal.ofReal_toReal h3, mul_div_assoc]
    rfl
end GlobalTheory.GaugeSubExists
