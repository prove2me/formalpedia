-- Prove2me | solution 1 for BddSupp.gradPot_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:15.862054+00:00
-- url     : https://prove2.me/submissions/7646b142-24da-49f8-b8e9-b51d139e0549

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_92.hex_cb.Thm_BddSupp_integrable_gradKer

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
namespace BddSupp
theorem _root_.solution {f : ℂ → ℝ} {M ρ : ℝ} (hf : BddSupp f M ρ) (w u : ℂ) :
    gradPot f w u = ∫ η, f η * gradKer (w - η) u := by
  unfold gradPot
  rw [ContinuousLinearMap.integral_apply (hf.integrable_gradKer w)]
  rfl
end BddSupp
