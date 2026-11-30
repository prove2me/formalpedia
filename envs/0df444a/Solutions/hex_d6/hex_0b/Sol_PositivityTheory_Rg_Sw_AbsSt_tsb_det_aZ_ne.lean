-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.tsb_det_aZ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:58:21.291796+00:00
-- url     : https://prove2.me/submissions/aa56fe22-418e-4c28-8222-2c76371bab76

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution {n : ℕ} (X : Fin n → ℝ) (z : ℂ) : (aZ X z).det ≠ 0 := by
  unfold aZ
  rw [det_fromBlocks_zero₂₁, det_diagonal, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _)
    (Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _)
end PositivityTheory.Rg.Sw.AbsSt
