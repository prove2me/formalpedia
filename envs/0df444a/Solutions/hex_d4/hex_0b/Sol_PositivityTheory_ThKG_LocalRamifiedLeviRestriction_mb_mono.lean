-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:54.340312+00:00
-- url     : https://prove2.me/submissions/6afa0d26-7950-42a4-96ba-e9ecdbfd8775

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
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
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {a b : k} (h : valuation k a ≤ valuation k b) {A : Matrix m n k} (hA : A ∈ mb m n a) : A ∈ mb m n b :=
  fun i j => (hA i j).trans h
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
