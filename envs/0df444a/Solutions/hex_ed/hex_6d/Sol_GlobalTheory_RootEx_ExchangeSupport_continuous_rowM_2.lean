-- Prove2me | solution 2 for GlobalTheory.RootEx.ExchangeSupport.continuous_rowM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:58.92348+00:00
-- url     : https://prove2.me/submissions/327e1915-2f8d-488d-8751-13adbd86be03

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeSupportAndFourierRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.ExchangeSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n] {c p : ℕ}
omit [Fintype n] [DecidableEq n] [ValuativeRel k] [IsNonarchimedeanLocalField k]
theorem solution : Continuous fun u : n → k => rowM c p u := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rowM; first | fun_prop | continuity | measurability | simp_all | aesop)
