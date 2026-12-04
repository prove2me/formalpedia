-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.denseRange_of_not_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:59.586487+00:00
-- url     : https://prove2.me/submissions/2c5c751c-dc72-4fa7-ac88-9958074d78c7

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
import Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ChowHt GlobalTheory.HermTools
open GlobalTheory GlobalTheory.HilbertSamuel
namespace GlobalTheory.HilbertSamuel
theorem _root_.solution {K : Type*} [Field K] {σ : K →+* ℂ} (hσ : ¬ComplexEmbedding.IsReal σ) :
    DenseRange σ := by
  rcases Complex.subfield_eq_of_closed (Subfield.isClosed_topologicalClosure σ.fieldRange) with h | h
  · refine absurd (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_)) hσ
    obtain ⟨r, hr⟩ := h.le (Subfield.le_topologicalClosure _ ⟨x, rfl⟩)
    rw [ComplexEmbedding.conjugate_coe_eq, ← hr]
    exact Complex.conj_ofReal r
  · rw [denseRange_iff_closure_range, ← RingHom.coe_fieldRange]
    exact congrArg (fun s : Subfield ℂ => (s : Set ℂ)) h
end GlobalTheory.HilbertSamuel
