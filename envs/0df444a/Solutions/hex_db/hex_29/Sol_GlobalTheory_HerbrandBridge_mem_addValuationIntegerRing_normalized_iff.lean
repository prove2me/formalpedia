-- Prove2me | solution 1 for GlobalTheory.HerbrandBridge.mem_addValuationIntegerRing_normalized_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:06:47.368239+00:00
-- url     : https://prove2.me/submissions/e262f702-c43d-4362-8b80-6b347d92bf2f

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Theorems.hex_24.hex_81.Thm_GlobalTheory_HerbrandBridge_toAddVal_apply
import Theorems.hex_b2.hex_ef.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_mem_addValuationIntegerRing_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity Classical
noncomputable section
open GlobalTheory GlobalTheory.HerbrandBridge
variable {C : Type} [Field C]
namespace GlobalTheory.HerbrandBridge
theorem _root_.solution (w : Valuation C ℝ≥0) (ℓ : C) (h0 : 0 < w ℓ) (h1 : w ℓ < 1) (x : C) :
    x ∈ Int0 (toAddVal w ℓ h0 h1) ↔ x ∈ w.valuationSubring := by
  rw [mem_addValuationIntegerRing_iff, toAddVal_apply, Valuation.mem_valuationSubring_iff]
  by_cases hx : x = 0
  · simp [hx]
  have hL : Real.log (w ℓ : ℝ) < 0 :=
    Real.log_neg (by exact_mod_cast h0) (by exact_mod_cast h1)
  have hx' : (0 : ℝ) < w x := by
    have := (Valuation.ne_zero_iff w).2 hx; exact_mod_cast pos_iff_ne_zero.2 this
  simp only [hx, if_false]
  rw [← WithTop.coe_zero, WithTop.coe_le_coe, div_nonneg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_le.2 hL)
    · have := (Real.log_nonpos_iff hx'.le).1 h
      exact_mod_cast this
  · intro h
    right
    exact ⟨Real.log_nonpos hx'.le (by exact_mod_cast h), hL.le⟩
end GlobalTheory.HerbrandBridge
