-- Prove2me | solution 1 for GlobalTheory.Cont.HolValueAt.valueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:01.01726+00:00
-- url     : https://prove2.me/submissions/d45f3c10-49bb-4ac0-aad8-24e85b6a01c7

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
namespace HolValueAt
theorem _root_.solution (a : HolValueAt h s₀ c) : ValueAt h s₀ c := by
  obtain ⟨H, ha, han, hv⟩ := a
  subst hv
  exact ⟨H, ha, laurentConst_of_tendsto (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩
end HolValueAt
end GlobalTheory.Cont
