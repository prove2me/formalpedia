-- Prove2me | Theorems.hex_1c.hex_0a.Thm_GroundTheory_Automorphic_isIrreducible_subquotientRep
-- name    : GroundTheory.Automorphic.isIrreducible_subquotientRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:01.350672+00:00
-- url     : https://prove2.me/theorems/1c0aa799-ea1c-516f-81d4-467b0ca5a5fe
-- title:
--   Automorphic: is Irreducible subquotient Rep
-- statement:
--   The Automorphic construction uses the is Irreducible subquotient Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L52-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L52-L88

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

theorem GroundTheory.Automorphic.isIrreducible_subquotientRep {A B : Subrepresentation ρ} (h : A ⋖ B) :
    (subquotientRep A B).IsIrreducible := by sorry
