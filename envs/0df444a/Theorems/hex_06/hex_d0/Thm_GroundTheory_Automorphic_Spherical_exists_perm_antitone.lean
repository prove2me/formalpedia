-- Prove2me | Theorems.hex_06.hex_d0.Thm_GroundTheory_Automorphic_Spherical_exists_perm_antitone
-- name    : GroundTheory.Automorphic.Spherical.exists_perm_antitone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:27:32.26916+00:00
-- url     : https://prove2.me/theorems/06d0ee9a-a365-58b6-a24a-07993943c5ee
-- title:
--   Spherical: exists perm antitone
-- statement:
--   The Spherical construction uses the exists perm antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L75-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L75-L100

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

theorem GroundTheory.Automorphic.Spherical.exists_perm_antitone {V : Type*} (H : (Fin n → ℤ) → V)
    (hH : ∀ (μ : Fin n → ℤ) (i j : Fin n), (j : ℕ) = i + 1 → μ j = μ i + 1 →
      H (μ ∘ Equiv.swap i j) = H μ)
    {l : Fin n → ℤ} (hl : Antitone l) (S : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), Antitone ((l + lamS S) ∘ σ) ∧
      H ((l + lamS S) ∘ σ) = H (l + lamS S) := by sorry
