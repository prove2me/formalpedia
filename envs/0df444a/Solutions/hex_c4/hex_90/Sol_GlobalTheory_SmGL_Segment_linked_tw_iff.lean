-- Prove2me | solution 1 for GlobalTheory.SmGL.Segment.linked_tw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:39.428002+00:00
-- url     : https://prove2.me/submissions/42eb3121-8003-4736-bb6f-bdeb16f9b9bd

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv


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
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Segment
open GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SmGL.Segment
theorem _root_.solution {Δ Δ' : Segment k} (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    Linked (Δ.tw χ hχ) (Δ'.tw χ hχ) ↔ Linked Δ Δ' := by
  refine ⟨fun h => ?_, fun h => h.tw χ hχ⟩
  have := h.tw χ⁻¹ hχ.inv
  rwa [tw_tw_inv, tw_tw_inv] at this
end GlobalTheory.SmGL.Segment
