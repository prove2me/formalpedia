-- Prove2me | solution 1 for GlobalTheory.Published.TemperedProduct.not_tempered_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:15:45.823937+00:00
-- url     : https://prove2.me/submissions/4bf9409b-ba9a-427b-9a3d-ad155f19ae4b

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_Published_TemperedProduct_coeffLp_detRep_one_iff
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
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
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.TemperedProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.Published.TemperedProduct
theorem _root_.solution {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) (hu : ¬ ∀ x, ‖(χ x : ℂ)‖ = 1) :
    IsSmooth (detRep (Fin 1) χ) ∧ (detRep (Fin 1) χ).IsIrreducible ∧ ¬ IsTemperedCoeff (detRep (Fin 1) χ) :=
  ⟨(isSmooth_ofChar_iff _).2 hχ.detChar, isIrreducible_ofChar _,
    fun h => hu ((coeffLp_detRep_one_iff _ hχ).1 (h 1 one_pos))⟩
end GlobalTheory.Published.TemperedProduct
