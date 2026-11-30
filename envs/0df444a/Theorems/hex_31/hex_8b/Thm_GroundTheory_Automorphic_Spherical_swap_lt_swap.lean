-- Prove2me | Theorems.hex_31.hex_8b.Thm_GroundTheory_Automorphic_Spherical_swap_lt_swap
-- name    : GroundTheory.Automorphic.Spherical.swap_lt_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:31:58.039623+00:00
-- url     : https://prove2.me/theorems/318bf897-5e25-5099-8a99-c8bfacfa5ef2
-- title:
--   Spherical: swap lt swap
-- statement:
--   The Spherical construction uses the swap lt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L401-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L401-L411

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

theorem GroundTheory.Automorphic.Spherical.swap_lt_swap {i j a b : Fin n} (hij : (j : ℕ) = i + 1) (hab : a < b)
    (hne : ¬(a = i ∧ b = j)) : Equiv.swap i j a < Equiv.swap i j b := by sorry
