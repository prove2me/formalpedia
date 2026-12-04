-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Khead.diff_cont_of_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:17:32.817697+00:00
-- url     : https://prove2.me/submissions/d19465a5-e79d-4348-b63c-1a2474b32708

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_2b.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_DiffContOfReg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set GlobalTheory.Cont GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Khead
variable {X : Type} [TopologicalSpace X] {h : X → ℝ}
namespace PositivityTheory.SiegelWeilFormula.Khead
theorem _root_.solution {G : ℂ → X → ℂ} {U : Set ℂ} (hU : ∀ s ∈ U, An.Reg h G s) :
    (∀ x, DifferentiableOn ℂ (G · x) U) ∧ ContinuousOn (fun y : ℂ × X => G y.1 y.2) (U ×ˢ univ) := by
  refine ⟨fun x s hs => ?_, fun y hy => ?_⟩
  · obtain ⟨S, hS, hR⟩ := hU s hs
    exact ((hR.hol x s (mem_of_mem_nhds hS)).differentiableAt hS).differentiableWithinAt
  · obtain ⟨S, hS, hR⟩ := hU y.1 hy.1
    exact (hR.cont.continuousAt (prod_mem_nhds hS univ_mem)).continuousWithinAt
end PositivityTheory.SiegelWeilFormula.Khead
