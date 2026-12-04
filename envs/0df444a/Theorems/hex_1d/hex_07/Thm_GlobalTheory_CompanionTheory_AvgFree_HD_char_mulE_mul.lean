-- Prove2me | Theorems.hex_1d.hex_07.Thm_GlobalTheory_CompanionTheory_AvgFree_HD_char_mulE_mul
-- name    : GlobalTheory.CompanionTheory.AvgFree.HD.char_mulE_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:41.060863+00:00
-- url     : https://prove2.me/theorems/1d077099-f5c2-5a3b-a24a-bd8bc3c89610
-- title:
--   HD: char mul E mul
-- statement:
--   The HD construction uses the char mul E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L69-L75

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
variable [LocallyCompactSpace B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.CompanionTheory.AvgFree.HD.char_mulE_mul (u v : Bˣ) :
    addEquivAddHaarChar (mulE (u * v)) = addEquivAddHaarChar (mulE u) * addEquivAddHaarChar (mulE v) := by sorry
