-- Prove2me | Theorems.hex_2d.hex_3b.Thm_Formalism_IndefR_Fin_HCount_exists_smul_of_map_residue_eq_zero
-- name    : Formalism.IndefR.Fin.HCount.exists_smul_of_map_residue_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:54.678824+00:00
-- url     : https://prove2.me/theorems/2d3bec53-e6a9-5046-a9a9-18e779c420ba
-- title:
--   HCount: exists smul of map residue eq zero
-- statement:
--   The HCount construction uses the exists smul of map residue eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L307-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L307-L312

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

theorem Formalism.IndefR.Fin.HCount.exists_smul_of_map_residue_eq_zero {ϖ : O} (hϖ : Irreducible ϖ) {m n : Type*} (N : Matrix m n O)
    (h : N.map (IsLocalRing.residue O) = 0) : ∃ Z : Matrix m n O, N = ϖ • Z := by sorry
