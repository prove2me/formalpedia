-- Prove2me | Theorems.hex_36.hex_19.Thm_GroundTheory_Automorphic_FourierWhittaker_uN_neg
-- name    : GroundTheory.Automorphic.FourierWhittaker.uN_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:06:57.06347+00:00
-- url     : https://prove2.me/theorems/36195b09-dbcd-5a04-aa6c-072309ad65b5
-- title:
--   Fourier Whittaker: u N neg
-- statement:
--   The Fourier Whittaker construction uses the u N neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/UMatColXEqFromBlocks.lean#L30-L31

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

theorem GroundTheory.Automorphic.FourierWhittaker.uN_neg (X : Pos n → R) : uN (-X) = -uN X := by sorry
