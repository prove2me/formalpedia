-- Prove2me | Theorems.hex_35.hex_36.Thm_GroundTheory_Automorphic_Spherical_permAct_permAct
-- name    : GroundTheory.Automorphic.Spherical.permAct_permAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:50.859775+00:00
-- url     : https://prove2.me/theorems/3536cdbb-bd94-5d8e-a3f9-4d84301fc3da
-- title:
--   Spherical: perm Act perm Act
-- statement:
--   The Spherical construction uses the perm Act perm Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L28-L31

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

theorem GroundTheory.Automorphic.Spherical.permAct_permAct (σ τ : Equiv.Perm (Fin n)) (p : LaurentRing n) :
    permAct σ (permAct τ p) = permAct (σ * τ) p := by sorry
