-- Prove2me | Theorems.hex_06.hex_f9.Thm_GlobalTheory_TypeAsm_covN_arith
-- name    : GlobalTheory.TypeAsm.covN_arith
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:42:48.381892+00:00
-- url     : https://prove2.me/theorems/06f9958f-7053-54d2-a426-598f0bb94f42
-- title:
--   Type Asm: cov N arith
-- statement:
--   The Type Asm construction uses the cov N arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentCovolumeFiniteBounded.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentCovolumeFiniteBounded.lean#L42-L59

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_b2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBoundsStatement
import Definitions.hex_c3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMapStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProofStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_4a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitiveStatement
import Definitions.hex_45.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseNormalFormRealFramesAtRealPlacesStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsBaseLatticeStabilizerFixedFrameUnipoteStatement
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModelsStatement
import Definitions.hex_c4.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealIntegralUnipotentBesselModelsCountableSubgroStatement
import Definitions.hex_0c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfStrictFundamentalSetsPlacewiseStatement
import Definitions.hex_3b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentCovolumeFiniteBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TypeAsm.covN_arith (v : ℝ) (hv : 1 ≤ v) (r k f : ℕ) :
    1 ≤ ((2 * v) ^ (-((r : ℝ) * k)) * 1 * 2 ^ (r * (k + 1) + r * (r - 1))) ^ f * v ^ (k * r * f) := by sorry
