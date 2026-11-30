-- Prove2me | Theorems.hex_0f.hex_3a.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_schur
-- name    : GroundTheory.Automorphic.Spherical.esymmL_mul_schur
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:53.863614+00:00
-- url     : https://prove2.me/theorems/0f3ade95-b0c5-59a6-b0a0-8dea89ee4beb
-- title:
--   Spherical: esymm L mul schur
-- statement:
--   The Spherical construction uses the esymm L mul schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L365-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldAlternant.lean#L365-L371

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

theorem GroundTheory.Automorphic.Spherical.esymmL_mul_schur (r : ℕ) (l : Fin n → ℤ) :
    esymmL n r * schur l = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, schur (l + lamS S) := by sorry
