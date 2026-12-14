-- Prove2me | solution 2 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.cont_cur
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:46:21.936494+00:00
-- url     : https://prove2.me/submissions/8fece2c6-91f3-48b8-ac1c-9b53dfb31baa

import Mathlib
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
theorem solution : Continuous fun (b : m × n → k) => (Matrix.of fun i j => b (i, j) : Matrix m n k) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
