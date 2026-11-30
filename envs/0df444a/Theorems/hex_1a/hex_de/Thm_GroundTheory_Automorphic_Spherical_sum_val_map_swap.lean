-- Prove2me | Theorems.hex_1a.hex_de.Thm_GroundTheory_Automorphic_Spherical_sum_val_map_swap
-- name    : GroundTheory.Automorphic.Spherical.sum_val_map_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:31.67517+00:00
-- url     : https://prove2.me/theorems/1ade0759-5596-524e-bf12-3def9cd5c8c6
-- title:
--   Spherical: sum val map swap
-- statement:
--   The Spherical construction uses the sum val map swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L60-L73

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

theorem GroundTheory.Automorphic.Spherical.sum_val_map_swap {S : Finset (Fin n)} {i j : Fin n} (hij : (j : ℕ) = i + 1) (hi : i ∉ S)
    (hj : j ∈ S) :
    ∑ x ∈ S.map (Equiv.swap i j).toEmbedding, (x : ℕ) + 1 = ∑ x ∈ S, (x : ℕ) := by sorry
