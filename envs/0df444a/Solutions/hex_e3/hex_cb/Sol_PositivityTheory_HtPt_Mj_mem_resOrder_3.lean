-- Prove2me | solution 3 for PositivityTheory.HtPt.Mj.mem_resOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:17:00.493517+00:00
-- url     : https://prove2.me/submissions/dd015624-5964-4d03-b92a-50747aa948e0

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}
variable {T H : Type} [CommGroup T] [CommGroup H]
theorem solution {ι : H →* T} {A : Subalgebra R (T → R)} {g : H → R} :
    g ∈ resOrder ι A ↔ ∃ f ∈ A, (fun h => f (ι h)) = g := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold resOrder; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
