-- Prove2me | Theorems.hex_22.hex_4b.Thm_Formalism_IndefR_Fin_HCount_mem_GLint
-- name    : Formalism.IndefR.Fin.HCount.mem_GLint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:15:47.872179+00:00
-- url     : https://prove2.me/theorems/224b3706-d791-5f23-81d7-50067954f4fd
-- title:
--   HCount: mem GLint
-- statement:
--   The HCount construction uses the mem GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L41-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L41-L62

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)

theorem Formalism.IndefR.Fin.HCount.mem_GLint {n : Type} [Fintype n] [DecidableEq n] (g : GL n L) :
    g ∈ Formalism.UG.GLint n O ↔ IntM O (g : Matrix n n L) ∧ IntM O ((g⁻¹ : GL n L) : Matrix n n L) := by sorry
