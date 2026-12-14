-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_LeadBlockGaussTail_measurable_ballInd_516d08b4ae20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:40.359804+00:00
-- url     : https://prove2.me/submissions/b74b8704-ced0-42df-b734-1f2ea25a2629

import Mathlib
import Definitions.hex_9d.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsLeadBlockGaussTail
import Definitions.hex_f3.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PLeadBlockGaussTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.LeadBlockGaussTail
theorem solution (ρ : ℝ) : Measurable (ballInd ρ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ballInd; first | fun_prop | continuity | measurability | simp_all | aesop)
