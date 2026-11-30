-- Prove2me | Theorems.hex_44.hex_6a.Thm_GroundTheory_PAdicHodge_AnnulusRing_coeff_mul
-- name    : GroundTheory.PAdicHodge.AnnulusRing.coeff_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:11:40.630659+00:00
-- url     : https://prove2.me/theorems/446a3331-9310-5ed0-83c5-3a911aa22c24
-- title:
--   Annulus Ring: coeff mul
-- statement:
--   The Annulus Ring construction uses the coeff mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L74-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L74-L74

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ}

theorem GroundTheory.PAdicHodge.AnnulusRing.coeff_mul (f g : AnnulusRing K I) : (f * g).coeff = cmul f.coeff g.coeff := by sorry
