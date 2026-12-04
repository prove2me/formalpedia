-- Prove2me | Theorems.hex_3e.hex_89.Thm_Formalism_IndefR_Fin_HCount_exists_GLint_map
-- name    : Formalism.IndefR.Fin.HCount.exists_GLint_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:16.723254+00:00
-- url     : https://prove2.me/theorems/3e899f0a-76df-5eaa-9213-5f092cf4cbd4
-- title:
--   HCount: exists GLint map
-- statement:
--   The HCount construction uses the exists GLint map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L447-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L447-L460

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
variable [IsDiscreteValuationRing O]

theorem Formalism.IndefR.Fin.HCount.exists_GLint_map {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n L} (hM : IntM O M)
    (U : Submodule (IsLocalRing.ResidueField O) (n → IsLocalRing.ResidueField O))
    (hU : finrank (IsLocalRing.ResidueField O) (LinearMap.range (redM O M).mulVecLin) =
      finrank (IsLocalRing.ResidueField O) U) :
    ∃ g : GL n L, g ∈ Formalism.UG.GLint n O ∧ LinearMap.range (redM O ((g : Matrix n n L) * M)).mulVecLin = U := by sorry
