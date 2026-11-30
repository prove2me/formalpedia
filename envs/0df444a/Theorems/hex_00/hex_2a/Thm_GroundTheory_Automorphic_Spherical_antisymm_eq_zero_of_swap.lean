-- Prove2me | Theorems.hex_00.hex_2a.Thm_GroundTheory_Automorphic_Spherical_antisymm_eq_zero_of_swap
-- name    : GroundTheory.Automorphic.Spherical.antisymm_eq_zero_of_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:53.828368+00:00
-- url     : https://prove2.me/theorems/002ae416-9b95-55fa-a431-cd670b96e583
-- title:
--   Spherical: antisymm eq zero of swap
-- statement:
--   The Spherical construction uses the antisymm eq zero of swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L42-L52

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm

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

theorem GroundTheory.Automorphic.Spherical.antisymm_eq_zero_of_swap {i j : Fin n} (hij : i ≠ j) {p : LaurentRing n}
    (h : permAct (Equiv.swap i j) p = p) : antisymm n p = 0 := by sorry
