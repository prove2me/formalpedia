-- Prove2me | Theorems.hex_18.hex_23.Thm_Formalism_IndefR_Fin_HCount_card_filter_reps
-- name    : Formalism.IndefR.Fin.HCount.card_filter_reps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:37.979475+00:00
-- url     : https://prove2.me/theorems/18239fd1-b7bd-5d32-9723-746cbc90929a
-- title:
--   HCount: card filter reps
-- statement:
--   The HCount construction uses the card filter reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L502-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L502-L580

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
open Classical

theorem Formalism.IndefR.Fin.HCount.card_filter_reps {ϖ : O} (hϖ : Irreducible ϖ) {n e : ℕ} {γ : GL (Fin n) L} (hγ : IsType O ϖ e γ)
    {R : Finset (GL (Fin n) L)} (hR : IsReps (Formalism.UG.GLint (Fin n) O) γ R)
    (P : Submodule (IsLocalRing.ResidueField O) (Fin n → IsLocalRing.ResidueField O) → Prop) :
    (R.filter fun h : GL (Fin n) L => P (LinearMap.range (redM O (h : Matrix (Fin n) (Fin n) L)).mulVecLin)).card =
      Nat.card {U : Submodule (IsLocalRing.ResidueField O) (Fin n → IsLocalRing.ResidueField O) //
        finrank (IsLocalRing.ResidueField O) U = n - e ∧ P U} := by sorry
