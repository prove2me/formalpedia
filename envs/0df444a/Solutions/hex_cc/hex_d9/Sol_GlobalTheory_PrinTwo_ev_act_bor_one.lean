-- Prove2me | solution 1 for GlobalTheory.PrinTwo.ev_act_bor_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T18:11:32.204628+00:00
-- url     : https://prove2.me/submissions/dae1aeca-0945-4bbd-ab9a-2004169125e0

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Theorems.hex_08.hex_6b.Thm_GlobalTheory_PrinTwo_ev_act
import Theorems.hex_45.hex_ba.Thm_GlobalTheory_PrinTwo_ev_bor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution {μ₁ μ₂ : kˣ →* ℂˣ} (f : PSp μ₁ μ₂) (a d : kˣ) (x : k) :
    ev (psRep μ₁ μ₂ (bor a d x) f) 1 = bchar μ₁ μ₂ a d * ev f 1 := by
  rw [ev_act, one_mul, ← mul_one (bor a d x), ev_bor]
end GlobalTheory.PrinTwo
