-- Prove2me | solution 1 for GlobalTheory.QPosCompare.IsForm.finrank_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:41:53.190708+00:00
-- url     : https://prove2.me/submissions/6a6fef8a-6f88-4bae-871c-9c2514ade669

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Theorems.hex_28.hex_5a.Thm_GlobalTheory_QPosCompare_IsForm_linInd
import Theorems.hex_7e.hex_97.Thm_GlobalTheory_QPosCompare_IsForm_finite
import Theorems.hex_49.hex_03.Thm_GlobalTheory_QPosCompare_span_image_eq
import Theorems.hex_ef.hex_dc.Thm_Formalism_IndefR_Links_Tw_linInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.QPosCompare
variable {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : K →+* ℂ} (j : X →ₛₗ[σ] E)
variable {j}
namespace GlobalTheory.QPosCompare
namespace IsForm
theorem _root_.solution (h : IsForm j) (T : Submodule K X) :
    finrank ℂ (Submodule.span ℂ (j '' (T : Set X))) = finrank K T := by
  have := h.finite
  rw [span_image_eq (finBasis K T)]
  have := finrank_span_eq_card (h.linInd ((finBasis K T).linearIndependent.map' T.subtype T.ker_subtype))
  rw [Fintype.card_fin] at this
  exact this
end IsForm
end GlobalTheory.QPosCompare
