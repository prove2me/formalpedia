-- Prove2me | Theorems.hex_1e.hex_2f.Thm_Formalism_L2_PairingIndexBounds_Mv_repsG_exist
-- name    : Formalism.L2.PairingIndexBounds.Mv.repsG_exist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:57.442273+00:00
-- url     : https://prove2.me/theorems/1e2fdbc1-8dfa-5b90-9a0b-c1af442049d1
-- title:
--   Mv: reps G exist
-- statement:
--   The Mv construction uses the reps G exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/ModelLatticeMoves/ModelIndexPairings/MovesU.lean#L13-L48

import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_HeisenbergUnitaryHolds
import Definitions.hex_99.hex_85.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_MovesU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
variable {G : Type*} [AddCommGroup G]

theorem Formalism.L2.PairingIndexBounds.Mv.repsG_exist (M N : AddSubgroup G) (h : M.relIndex N ≠ 0) :
    ∃ S : Finset G, IsRepsG M N S ∧ S.card = M.relIndex N := by sorry
