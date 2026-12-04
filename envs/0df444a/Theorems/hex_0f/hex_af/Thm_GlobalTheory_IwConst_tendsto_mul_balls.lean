-- Prove2me | Theorems.hex_0f.hex_af.Thm_GlobalTheory_IwConst_tendsto_mul_balls
-- name    : GlobalTheory.IwConst.tendsto_mul_balls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:56:01.594234+00:00
-- url     : https://prove2.me/theorems/0faffc99-739c-56c3-ab8e-339b310169db
-- title:
--   Iw Const: tendsto mul balls
-- statement:
--   The Iw Const construction uses the tendsto mul balls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaIntegrationFormulaConstant.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaIntegrationFormulaConstant.lean#L65-L79

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLeviStatement
import Definitions.hex_b5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadiStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_9c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebraStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProdStatement
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLeviStatement
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLieAlgebrasRelativePositionStatement
import Definitions.hex_2b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaGaugeDefiniteAndUnitBodyVolumeStatement
import Definitions.hex_76.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagDimensionCountStatement
import Definitions.hex_18.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedIwasawaIntegralSmallBallAsymptoticsStatement
import Definitions.hex_a0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SlabMeasureSqueezeStatement
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLintegralUnfoldCompactLeviStatement
import Definitions.hex_6d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightInvariantEqSmulLeftInvariantProbabilityStatement
import Definitions.hex_37.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusPropertiesStatement
import Definitions.hex_a9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoSmallBallDensityOfSqueezeStatement
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaIntegrationFormulaConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
open Filter Topology

theorem GlobalTheory.IwConst.tendsto_mul_balls {f g : ℝ → ENNReal} {d e : ℕ} {V : ENNReal} (hV : V ≠ ⊤)
    (hf : Tendsto (fun r : ℝ => f r / ENNReal.ofReal (r ^ d)) (𝓝[>] 0) (𝓝 (ballVol d)))
    (hg : Tendsto (fun r : ℝ => g r / ENNReal.ofReal (r ^ e)) (𝓝[>] 0) (𝓝 (ballVol e))) :
    Tendsto (fun r : ℝ => V * f r * g r / ENNReal.ofReal (r ^ (d + e))) (𝓝[>] 0)
      (𝓝 (V * (ballVol d * ballVol e))) := by sorry
