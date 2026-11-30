-- Prove2me | Theorems.hex_0c.hex_52.Thm_GlobalTheory_GradedKFin_kset_one
-- name    : GlobalTheory.GradedKFin.kset_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:51:14.769229+00:00
-- url     : https://prove2.me/theorems/0c524fb2-f322-5e90-adf0-614f75ad3917
-- title:
--   Graded KFin: kset one
-- statement:
--   The Graded KFin construction uses the kset one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsHCModuleOfGradedDenseGK.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsHCModuleOfGradedDenseGK.lean#L16-L21

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_f7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalStableLeISupEigen
import Definitions.hex_1b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHCModuleOfGradedDenseGK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
open GlobalTheory GlobalTheory.GradedKFin
variable {p q : ℕ}

theorem GlobalTheory.GradedKFin.kset_one (T : GrpData p q) : (1 : T.G) ∈ T.Kset := by sorry
