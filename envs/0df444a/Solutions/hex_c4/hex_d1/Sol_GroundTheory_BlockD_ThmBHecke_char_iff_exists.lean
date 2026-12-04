-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.char_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:27:54.904393+00:00
-- url     : https://prove2.me/submissions/1188c8d4-ddec-4fc6-aca2-1874f9f7c246

import Mathlib
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Theorems.hex_0e.hex_2f.Thm_GroundTheory_BlockD_ThmBHecke_finPart_mul_incA_mem_iff
import Theorems.hex_19.hex_1f.Thm_GroundTheory_BlockD_ThmBHecke_inv_mem_adicCompletionIntegers_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution {e : AE F E} (h01 : ∀ w, (adeleEquiv F E e).2 w = 0 ∨ (adeleEquiv F E e).2 w = 1)
    {x : 𝓞 E} (hx : x ≠ 0) :
    finPart F E (e * incA F E ((x : E)⁻¹)) ∉ intAE F E ↔
      ∃ w, (adeleEquiv F E e).2 w = 1 ∧ x ∈ w.asIdeal := by
  rw [finPart_mul_incA_mem_iff]
  constructor
  · intro h
    push_neg at h
    obtain ⟨w, hw⟩ := h
    rcases h01 w with h0 | h1
    · rw [h0, zero_mul] at hw
      exact absurd (zero_mem _) hw
    · rw [h1, one_mul, inv_mem_adicCompletionIntegers_iff w hx, not_not] at hw
      exact ⟨w, h1, hw⟩
  · rintro ⟨w, h1, hxw⟩ hall
    have := hall w
    rw [h1, one_mul, inv_mem_adicCompletionIntegers_iff w hx] at this
    exact this hxw
end GroundTheory.BlockD.ThmBHecke
