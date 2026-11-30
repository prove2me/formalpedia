-- Prove2me | Theorems.hex_03.hex_88.Thm_GroundTheory_Automorphic_FourierWhittaker_uMat_colX_eq_blockMat
-- name    : GroundTheory.Automorphic.FourierWhittaker.uMat_colX_eq_blockMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:06:56.487728+00:00
-- url     : https://prove2.me/theorems/0388e0f8-714e-5f38-8992-288779e2e0b1
-- title:
--   Fourier Whittaker: u Mat col X eq block Mat
-- statement:
--   The Fourier Whittaker construction uses the u Mat col X eq block Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L215-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L215-L219

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {n : ℕ} {R : Type*} [CommRing R]
variable {j : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.uMat_colX_eq_blockMat {i : ℕ} (hi : i < j) (hj : j ≤ n) (ξ : Fin i → R) :
    uMat (colX (n := n) i ξ) = blockMat hj (uMat (colX (n := j) i ξ)) := by sorry
