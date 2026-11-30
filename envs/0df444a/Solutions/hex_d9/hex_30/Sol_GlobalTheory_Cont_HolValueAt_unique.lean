-- Prove2me | solution 1 for GlobalTheory.Cont.HolValueAt.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:15.55614+00:00
-- url     : https://prove2.me/submissions/a7000e87-36ae-4473-902e-c65835165337

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_Cont_HolValueAt_valueAt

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
theorem _root_.solution (a : HolValueAt h s₀ c) (b : HolValueAt h s₀ c') : c = c' := ValueAt.unique a.valueAt b.valueAt
end HolValueAt
end GlobalTheory.Cont
