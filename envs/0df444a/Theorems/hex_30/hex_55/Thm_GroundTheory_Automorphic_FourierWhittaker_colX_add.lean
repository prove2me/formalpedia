-- Prove2me | Theorems.hex_30.hex_55.Thm_GroundTheory_Automorphic_FourierWhittaker_colX_add
-- name    : GroundTheory.Automorphic.FourierWhittaker.colX_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:10:46.878318+00:00
-- url     : https://prove2.me/theorems/3055aff9-95c2-418f-82fc-2caa27aa870c
-- title:
--   Fourier Whittaker: col X add
-- statement:
--   The Fourier Whittaker construction uses the col X add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L75-L76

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

theorem GroundTheory.Automorphic.FourierWhittaker.colX_add (k : ℕ) (x y : Fin k → R) : colX (n := n) k (x + y) = colX k x + colX k y := by sorry
