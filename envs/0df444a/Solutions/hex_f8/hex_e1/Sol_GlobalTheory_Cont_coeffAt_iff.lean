-- Prove2me | solution 1 for GlobalTheory.Cont.coeffAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:22.537813+00:00
-- url     : https://prove2.me/submissions/640943fa-e74a-48d1-b394-84902d09c26c

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_23.hex_a8.Thm_GlobalTheory_Cont_CoeffAt_laurent_eq
import Theorems.hex_a1.hex_4f.Thm_GlobalTheory_Cont_coeffAt_laurent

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
theorem _root_.solution : CoeffAt h s₀ n c ↔ s₀ ∈ contDom h ∧ laurent h s₀ n = c := by
  constructor
  · intro a
    obtain ⟨H, ha, -⟩ := id a
    exact ⟨⟨H, ha⟩, a.laurent_eq⟩
  · rintro ⟨hs, rfl⟩
    exact coeffAt_laurent hs n
end GlobalTheory.Cont
