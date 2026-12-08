-- Prove2me | solution 3 for PositivityTheory.ThKCT.SchI.J_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:59.399399+00:00
-- url     : https://prove2.me/submissions/6a9c70aa-6215-40ad-8f4d-495e3ae4c28a

import Mathlib
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_8d.hex_fc.Def_Development_WeilBound_ThetaLifts_SmallCones_SchInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open PositivityTheory.ThKCT.SchI
open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution (k j : ℕ) (f : SchwartzMap V ℂ) : J k j f = jet k j f := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold jet; first | rfl | simp_all | ring | omega | grind | aesop)
