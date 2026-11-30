-- Prove2me | Theorems.hex_39.hex_62.Thm_GroundTheory_Automorphic_Spherical_antitone_lamS_initSeg
-- name    : GroundTheory.Automorphic.Spherical.antitone_lamS_initSeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:27:29.25038+00:00
-- url     : https://prove2.me/theorems/39624faa-f1e9-5a11-b12c-4db3f8183b5c
-- title:
--   Spherical: antitone lam S init Seg
-- statement:
--   The Spherical construction uses the antitone lam S init Seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldRecursion.lean#L202-L206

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

theorem GroundTheory.Automorphic.Spherical.antitone_lamS_initSeg {r : ℕ} (hr : r ≤ n) : Antitone (lamS (initSeg hr)) := by sorry
