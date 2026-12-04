-- Prove2me | Theorems.hex_21.hex_a4.Thm_Formalism_IndefR_Fin_HCount_rank_red
-- name    : Formalism.IndefR.Fin.HCount.rank_red
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:13.708926+00:00
-- url     : https://prove2.me/theorems/21a41178-5be4-5325-b8d4-4b203a61d6b8
-- title:
--   HCount: rank red
-- statement:
--   The HCount construction uses the rank red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L224-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L224-L293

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

theorem Formalism.IndefR.Fin.HCount.rank_red {ϖ : O} (hϖ : Irreducible ϖ) {n : Type} [Fintype n] [DecidableEq n] {e : ℕ} {γ : GL n L}
    (h1 : IntM O (γ : Matrix n n L)) (h2 : IntM O ((ϖ : L) • ((γ⁻¹ : GL n L) : Matrix n n L)))
    {u : O} (hu : IsUnit u) (hd : (γ : Matrix n n L).det = (ϖ : L) ^ e * u) :
    e ≤ Fintype.card n ∧ (redM O (γ : Matrix n n L)).rank = Fintype.card n - e := by sorry
