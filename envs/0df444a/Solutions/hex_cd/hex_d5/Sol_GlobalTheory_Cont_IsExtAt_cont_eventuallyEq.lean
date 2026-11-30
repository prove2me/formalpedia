-- Prove2me | solution 1 for GlobalTheory.Cont.IsExtAt.cont_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:51:35.274458+00:00
-- url     : https://prove2.me/submissions/a74e6f2f-ddd4-456e-baff-fccc6e504a7b

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_Cont_HolValueAt_valueAt
import Theorems.hex_e9.hex_3c.Thm_GlobalTheory_Cont_ValueAt_cont_eq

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
namespace IsExtAt
theorem _root_.solution (a : IsExtAt h s₀ H) : cont h =ᶠ[𝓝[≠] s₀] H := by
  have h1 := a.meromorphicAt.eventually_analyticAt
  have h2 : ∀ᶠ s in 𝓝[≠] s₀, IsExtAt h s H := nhdsWithin_le_nhds a.eventually
  filter_upwards [h1, h2] with s hs1 hs2
  exact (HolValueAt.valueAt ⟨H, hs2, hs1, rfl⟩).cont_eq
end IsExtAt
end GlobalTheory.Cont
