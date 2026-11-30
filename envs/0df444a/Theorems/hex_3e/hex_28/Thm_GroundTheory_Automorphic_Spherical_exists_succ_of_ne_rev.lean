-- Prove2me | Theorems.hex_3e.hex_28.Thm_GroundTheory_Automorphic_Spherical_exists_succ_of_ne_rev
-- name    : GroundTheory.Automorphic.Spherical.exists_succ_of_ne_rev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:54.531154+00:00
-- url     : https://prove2.me/theorems/3e2821a6-0554-50b1-aac6-77e1412b2373
-- title:
--   Spherical: exists succ of ne rev
-- statement:
--   The Spherical construction uses the exists succ of ne rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L195-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L195-L213

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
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
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.exists_succ_of_ne_rev {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ Fin.revPerm) :
    ∃ a b : Fin n, a < b ∧ (σ b : ℕ) = σ a + 1 := by sorry
