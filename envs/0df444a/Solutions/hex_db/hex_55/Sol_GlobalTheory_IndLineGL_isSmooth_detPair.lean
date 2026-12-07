-- Prove2me | solution 1 for GlobalTheory.IndLineGL.isSmooth_detPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:22.805912+00:00
-- url     : https://prove2.me/submissions/78e62a7a-02f3-4748-8056-cb37855f5746

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL
theorem _root_.solution (a a' : ℕ) {α₀ β₀ : kˣ →* ℂˣ} (hα : IsSmoothChar α₀) (hβ : IsSmoothChar β₀) :
    IsSmooth (detPair k a a' α₀ β₀) :=
  isSmooth_comp (isSmooth_extTensor ((isSmooth_ofChar_iff (detChar (Fin a) α₀)).2 hα.detChar)
    ((isSmooth_ofChar_iff (detChar (Fin a') β₀)).2 hβ.detChar)) _
    (show Continuous fun g : Levi k (Two (Fin a) (Fin a')) => (g false, g true) from
      (continuous_apply false).prodMk (continuous_apply true))
end GlobalTheory.IndLineGL
