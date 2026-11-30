-- Prove2me | Theorems.hex_25.hex_79.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_add
-- name    : GroundTheory.Automorphic.FourierWhittaker.colGL_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:08:15.301739+00:00
-- url     : https://prove2.me/theorems/2579aef3-fb3d-4e13-911d-c72da4e07588
-- title:
--   Fourier Whittaker: col GL add
-- statement:
--   The Fourier Whittaker construction uses the col GL add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L123-L127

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

theorem GroundTheory.Automorphic.FourierWhittaker.colGL_add (k : ℕ) (x y : Fin k → R) :
    colGL (n := n) k (x + y) = colGL k x * colGL k y := by sorry
