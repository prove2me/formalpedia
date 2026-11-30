-- Prove2me | Theorems.hex_36.hex_02.Thm_GroundTheory_Automorphic_IsSubquotient_exists_bijective
-- name    : GroundTheory.Automorphic.IsSubquotient.exists_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:15.428489+00:00
-- url     : https://prove2.me/theorems/360252d4-70c0-5f6b-886f-4338f50703fe
-- title:
--   Is Subquotient: exists bijective
-- statement:
--   The Is Subquotient construction uses the exists bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthJacquet.lean#L134-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthJacquet.lean#L134-L171

import Mathlib
import Definitions.hex_47.hex_e2.Def_GroundTheory_AutomorphicForms_FiniteLengthSubquotient
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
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
open Function
variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W] {ρ : Representation ℂ G V} {π : Representation ℂ G W}

theorem GroundTheory.Automorphic.IsSubquotient.exists_bijective [π.IsIrreducible] [ρ.IsIrreducible]
    (h : IsSubquotient π ρ) : ∃ e : Representation.IntertwiningMap π ρ, Bijective e := by sorry
