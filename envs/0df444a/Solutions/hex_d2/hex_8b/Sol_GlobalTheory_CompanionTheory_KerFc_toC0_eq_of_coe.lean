-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KerFc.toC0_eq_of_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:42:10.648899+00:00
-- url     : https://prove2.me/submissions/5b4f83fc-b5fc-4b88-bcd4-7144cc032d2a

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_b2.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiResolventIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.KerFc
theorem _root_.solution (p : C₀(ℝ, ℂ)) (f : ℝ → ℂ) (h : ∀ y, p y = f y) : toC0 f = p := by
  have hf : f = ⇑p := funext fun y => (h y).symm
  subst hf
  have hc : Continuous (⇑p) ∧ Tendsto (⇑p) (cocompact ℝ) (𝓝 0) := ⟨p.continuous, p.zero_at_infty'⟩
  unfold toC0
  rw [dif_pos hc]
  ext y
  rfl
end GlobalTheory.CompanionTheory.KerFc
