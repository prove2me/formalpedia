-- Prove2me | solution 1 for GlobalTheory.Cont.ValueAt.cont_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:43:18.340557+00:00
-- url     : https://prove2.me/submissions/af2c5a89-1bdd-4236-9dd6-c5ac1750e5c1

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_9e.hex_c7.Thm_GlobalTheory_Cont_IsExtAt_valueAt_iff
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_Cont_valueAt_iff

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
namespace ValueAt
theorem _root_.solution (a : ValueAt h s₀ c) : cont h s₀ = c := (valueAt_iff.mp a).2
end ValueAt
end GlobalTheory.Cont
