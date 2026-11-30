-- Prove2me | Theorems.hex_0f.hex_c3.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_mul_blockGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.colGL_mul_blockGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:08:11.111603+00:00
-- url     : https://prove2.me/theorems/0fc3af85-1d2d-4183-b7c0-8d802c5f1ffa
-- title:
--   Fourier Whittaker: col GL mul block GL
-- statement:
--   The Fourier Whittaker construction uses the col GL mul block GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L253-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L253-L261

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

theorem GroundTheory.Automorphic.FourierWhittaker.colGL_mul_blockGL (hj : j < n) (h : GL (Fin j) R) (x : Fin j → R) :
    colGL (n := n) j x * blockGL hj.le h =
      blockGL hj.le h * colGL j (((h⁻¹ : GL (Fin j) R) : Matrix (Fin j) (Fin j) R).mulVec x) := by sorry
