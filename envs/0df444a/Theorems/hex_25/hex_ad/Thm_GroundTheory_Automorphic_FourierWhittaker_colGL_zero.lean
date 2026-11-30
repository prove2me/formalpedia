-- Prove2me | Theorems.hex_25.hex_ad.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_zero
-- name    : GroundTheory.Automorphic.FourierWhittaker.colGL_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:12:17.919155+00:00
-- url     : https://prove2.me/theorems/25adfbdc-2198-46a5-b6ee-b83545ad2bcd
-- title:
--   Fourier Whittaker: col GL zero
-- statement:
--   The Fourier Whittaker construction uses the col GL zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L129-L130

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

theorem GroundTheory.Automorphic.FourierWhittaker.colGL_zero (k : ℕ) : colGL (n := n) (R := R) k 0 = 1 := by sorry
