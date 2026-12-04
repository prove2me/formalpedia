-- Prove2me | Theorems.hex_40.hex_6e.Thm_GroundTheory_PAdicHodge_Robba_convergesAt_add
-- name    : GroundTheory.PAdicHodge.Robba.convergesAt_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:01:32.841726+00:00
-- url     : https://prove2.me/theorems/406ecfcc-5fc1-5fd8-8429-e1731d9473b0
-- title:
--   Robba: converges At add
-- statement:
--   The Robba construction uses the converges At add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L88-L89

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable {f g : Robba K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Robba.convergesAt_add (hρ : 0 < ρ) (hf : ConvergesAt f.coeff ρ) (hg : ConvergesAt g.coeff ρ) :
    ConvergesAt (f + g).coeff ρ := by sorry
