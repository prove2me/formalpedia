-- Prove2me | solution 1 for GlobalTheory.Eis.EisRegularAt.eisPoleLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:31:02.681609+00:00
-- url     : https://prove2.me/submissions/278c3741-6576-437f-8192-10e8826ba6b7

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_Cont_IsExtAt_cont_eventuallyEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal ComplexConjugate
open Filter Topology Set Metric MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.Mem.Th (InfF CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis
variable {D : D7} {V : HSp D} {Φ : ℂ → GA D (dblSp V) → ℂ} {s₀ : ℂ} {j k : ℕ}
namespace GlobalTheory.Eis
namespace EisRegularAt
theorem _root_.solution (h : EisRegularAt V Φ s₀ k) (hE : EisContinues V Φ) : EisPoleLE V Φ s₀ k := by
  obtain ⟨r, H, hr, e, hd, -⟩ := h
  refine ⟨hE.1, fun g => ?_⟩
  obtain ⟨E, hE⟩ := hE.2 g
  refine (hE.isExtAt trivial).poleLE_iff.2 ⟨H s₀ g, (((hd g).continuousOn.continuousAt
    (ball_mem_nhds _ hr)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [(hE.isExtAt (s₀ := s₀) trivial).cont_eventuallyEq, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s₀ hr)] with s h2 h3 h4
  rw [e s h4 h3, ← h2]; rfl
end EisRegularAt
end GlobalTheory.Eis
