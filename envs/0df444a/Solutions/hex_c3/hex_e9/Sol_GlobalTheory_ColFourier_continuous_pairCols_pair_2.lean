-- Prove2me | solution 2 for GlobalTheory.ColFourier.continuous_pairCols_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:41:06.831998+00:00
-- url     : https://prove2.me/submissions/2f7c7b68-1450-4683-b44a-7248e9b723a6

import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierMemSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A C : Type} [Fintype A] [DecidableEq C]
omit [DecidableEq C]
theorem solution (P : Finset C) :
    Continuous fun q : Matrix A C k × Matrix A P k => pairCols P q.1 q.2 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold pairCols; first | fun_prop | continuity | measurability | simp_all | aesop)
