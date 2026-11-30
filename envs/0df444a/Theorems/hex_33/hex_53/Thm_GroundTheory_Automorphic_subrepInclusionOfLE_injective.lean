-- Prove2me | Theorems.hex_33.hex_53.Thm_GroundTheory_Automorphic_subrepInclusionOfLE_injective
-- name    : GroundTheory.Automorphic.subrepInclusionOfLE_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:00.458179+00:00
-- url     : https://prove2.me/theorems/335358a0-6a95-5f8f-b4e3-7ebca73366d6
-- title:
--   Automorphic: subrep Inclusion Of LE injective
-- statement:
--   The Automorphic construction uses the subrep Inclusion Of LE injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L40-L44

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

theorem GroundTheory.Automorphic.subrepInclusionOfLE_injective {A B : Subrepresentation ρ} (h : A ≤ B) :
    Injective (subrepInclusionOfLE h) := by sorry
