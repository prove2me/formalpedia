-- Prove2me | Theorems.hex_2b.hex_7b.Thm_GroundTheory_Automorphic_Spherical_schur_eq_zero_of_ascent
-- name    : GroundTheory.Automorphic.Spherical.schur_eq_zero_of_ascent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:57.909914+00:00
-- url     : https://prove2.me/theorems/2b7b6d80-3d91-5b84-9cd0-e4ef8966526c
-- title:
--   Spherical: schur eq zero of ascent
-- statement:
--   The Spherical construction uses the schur eq zero of ascent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L373-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L373-L380

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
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

theorem GroundTheory.Automorphic.Spherical.schur_eq_zero_of_ascent {μ : Fin n → ℤ} {i j : Fin n} (hij : (j : ℕ) = i + 1)
    (hμ : μ j = μ i + 1) : schur μ = 0 := by sorry
