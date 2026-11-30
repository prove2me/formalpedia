-- Prove2me | solution 1 for GlobalTheory.Cont.Continues.holValueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:14:23.760724+00:00
-- url     : https://prove2.me/submissions/ce54c94b-b1f3-4dd8-a60d-87e9177dc9e5

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
namespace Continues
theorem _root_.solution (a : Continues h) (hU : IsPreconnected U) (hσ : rightOf σ ⊆ U) (b : AnalyticOnNhd ℂ H U)
    (e : EqRight H h) (hs : s₀ ∈ U) : HolValueAt h s₀ (H s₀) := by
  obtain ⟨H0, hH0⟩ := a
  have ha := hH0.isExtAt (mem_univ s₀)
  rw [ha.holValueAt_iff]
  have heq : H0 =ᶠ[𝓝[≠] s₀] H := eventuallyEq_of_isPreconnected hU hσ (fun x _ => hH0.2.1 x (mem_univ x))
    b.meromorphicOn (hH0.2.2.trans e.symm) hs
  exact ((b s₀ hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm
end Continues
end GlobalTheory.Cont
