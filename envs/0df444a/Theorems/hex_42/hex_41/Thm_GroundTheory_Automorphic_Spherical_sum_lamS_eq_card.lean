-- Prove2me | Theorems.hex_42.hex_41.Thm_GroundTheory_Automorphic_Spherical_sum_lamS_eq_card
-- name    : GroundTheory.Automorphic.Spherical.sum_lamS_eq_card
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:27:25.991438+00:00
-- url     : https://prove2.me/theorems/4241e87d-1d99-5958-9eb2-e0784cf7b368
-- title:
--   Spherical: sum lam S eq card
-- statement:
--   The Spherical construction uses the sum lam S eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L138-L141

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.sum_lamS_eq_card (S A : Finset (Fin n)) :
    ∑ i ∈ A, lamS S i = ((A.filter (· ∈ S)).card : ℤ) := by sorry
