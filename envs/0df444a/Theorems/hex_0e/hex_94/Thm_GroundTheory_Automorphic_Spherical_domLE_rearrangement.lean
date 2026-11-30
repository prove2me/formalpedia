-- Prove2me | Theorems.hex_0e.hex_94.Thm_GroundTheory_Automorphic_Spherical_domLE_rearrangement
-- name    : GroundTheory.Automorphic.Spherical.domLE_rearrangement
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:31.544541+00:00
-- url     : https://prove2.me/theorems/0e9452c7-c83a-58d2-a447-7c893a436ff6
-- title:
--   Spherical: dom LE rearrangement
-- statement:
--   The Spherical construction uses the dom LE rearrangement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L169-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L169-L193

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

theorem GroundTheory.Automorphic.Spherical.domLE_rearrangement {l : Fin n → ℤ} (hl : Antitone l) {r : ℕ} (hr : r ≤ n)
    {S : Finset (Fin n)} (hS : S.card = r) (σ : Equiv.Perm (Fin n)) :
    DomLE ((l + lamS S) ∘ σ) (l + lamS (initSeg hr)) := by sorry
