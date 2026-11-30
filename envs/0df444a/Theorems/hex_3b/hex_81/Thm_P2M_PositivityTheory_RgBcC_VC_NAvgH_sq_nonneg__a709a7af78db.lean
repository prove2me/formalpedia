-- Prove2me | Theorems.hex_3b.hex_81.Thm_P2M_PositivityTheory_RgBcC_VC_NAvgH_sq_nonneg__a709a7af78db
-- name    : P2M_PositivityTheory_RgBcC_VC_NAvgH_sq_nonneg__a709a7af78db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:39.945057+00:00
-- url     : https://prove2.me/theorems/3b81513d-4fd5-58a4-a94a-a8f9659ab971
-- title:
--   P2 M Positivity Theory Rg Bc C VC NAvg H sq nonneg  a709a7af78db: P2 M Positivity Theory Rg Bc C VC NAvg H sq nonneg  a709a7af78db
-- statement:
--   The P2 M Positivity Theory Rg Bc C VC NAvg H sq nonneg  a709a7af78db construction uses the P2 M Positivity Theory Rg Bc C VC NAvg H sq nonneg  a709a7af78db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/SecondCountableG.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/GelfandFlags/SecondCountableG.lean#L19-L20

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_07.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_SecondCountableG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Topology
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.NAvgH
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_VC_NAvgH_sq_nonneg__a709a7af78db (A : Mat n) : 0 ≤ _root_.PositivityTheory.RgBcC.VC.NAvgH.sq A := by sorry

alias «PositivityTheory».«RgBcC».«VC».«NAvgH».«sq_nonneg'» := P2M_PositivityTheory_RgBcC_VC_NAvgH_sq_nonneg__a709a7af78db
