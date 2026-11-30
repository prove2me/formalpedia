-- Prove2me | Theorems.hex_43.hex_fe.Thm_GroundTheory_Automorphic_Spherical_defect_add
-- name    : GroundTheory.Automorphic.Spherical.defect_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:29.163792+00:00
-- url     : https://prove2.me/theorems/43fe7627-f057-5d86-be3b-cf22670c5b4e
-- title:
--   Spherical: defect add
-- statement:
--   The Spherical construction uses the defect add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L195-L200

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

theorem GroundTheory.Automorphic.Spherical.defect_add (a b : Fin n → ℤ) : defect (a + b) = defect a + defect b := by sorry
