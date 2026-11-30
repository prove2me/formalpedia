-- Prove2me | Theorems.hex_33.hex_c1.Thm_GlobalTheory_GaussFibre_integrable_gaussSp
-- name    : GlobalTheory.GaussFibre.integrable_gaussSp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:35:51.278163+00:00
-- url     : https://prove2.me/theorems/33c1b81b-2b1a-50bb-adae-5bb9fd2378b5
-- title:
--   Gauss Fibre: integrable gauss Sp
-- statement:
--   The Gauss Fibre construction uses the integrable gauss Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralGaussianHermitianNormFibreEqDeriv.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralGaussianHermitianNormFibreEqDeriv.lean#L114-L122

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianNormFibreDilationStatement
import Definitions.hex_84.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralGaussianHermitianNormFibreEqDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot GlobalTheory.GaugeQuot GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.GaussFibre
variable {P Q : ℕ}

theorem GlobalTheory.GaussFibre.integrable_gaussSp : Integrable (gaussSp : Sp P Q → ℝ) := by sorry
