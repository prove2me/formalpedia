-- Prove2me | Theorems.hex_0f.hex_48.Thm_GroundTheory_Automorphic_Spherical_hlR_zero
-- name    : GroundTheory.Automorphic.Spherical.hlR_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:53.313755+00:00
-- url     : https://prove2.me/theorems/0f482bb4-35e6-5173-81c3-d26ef62c0f20
-- title:
--   Spherical: hl R zero
-- statement:
--   The Spherical construction uses the hl R zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L292-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L292-L392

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

theorem GroundTheory.Automorphic.Spherical.hlR_zero (t : ℂ) (ht : Function.Injective fun k : ℕ => t ^ k) :
    hlR t (0 : Fin n → ℤ) = algebraMap ℂ (LaurentRing n) (vPoly n t) := by sorry
