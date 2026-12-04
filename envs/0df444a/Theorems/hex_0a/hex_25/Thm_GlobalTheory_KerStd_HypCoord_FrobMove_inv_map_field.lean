-- Prove2me | Theorems.hex_0a.hex_25.Thm_GlobalTheory_KerStd_HypCoord_FrobMove_inv_map_field
-- name    : GlobalTheory.KerStd.HypCoord.FrobMove.inv_map_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:53:41.31435+00:00
-- url     : https://prove2.me/theorems/0a25970a-6d4f-5aae-9616-3a25463504f2
-- title:
--   Frob Move: inv map field
-- statement:
--   The Frob Move construction uses the inv map field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusLiftMovesLetterCoordinates.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusLiftMovesLetterCoordinates.lean#L11-L17

import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_41.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusLiftMovesLetterCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord GlobalTheory.KerStd.HypCoord.FrobMove

theorem GlobalTheory.KerStd.HypCoord.FrobMove.inv_map_field {E K : Type*} [Field E] [Field K] (f : E →+* K) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n E) : (M.map f)⁻¹ = M⁻¹.map f := by sorry
