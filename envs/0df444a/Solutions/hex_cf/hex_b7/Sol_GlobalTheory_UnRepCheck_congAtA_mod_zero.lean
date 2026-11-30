-- Prove2me | solution 1 for GlobalTheory.UnRepCheck.congAtA_mod_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:26.021336+00:00
-- url     : https://prove2.me/submissions/38a5b506-fc40-4f7f-a0b6-47d31613fc00

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]
namespace GlobalTheory.UnRepCheck
theorem _root_.solution {n N : ℕ} (hN : N ≠ 1) (L : Submodule (𝓞 E) (Fin n → E))
    {k : Matrix (Fin n) (Fin n) (RA F E)} (h : CongAtA F L N 0 k) :
    ∀ z ∈ hat F (L : Set (Fin n → E)), k *ᵥ z = z := by
  obtain ⟨t, ht, h⟩ := h
  intro z hz
  obtain ⟨w, -, hw⟩ := h z hz
  have ht0 : (t : F) ≠ 0 := by
    have : t ≠ 0 := by rintro rfl; exact hN (by simpa using ht)
    exact_mod_cast this
  rw [zero_smul, ← Nat.cast_smul_eq_nsmul F] at hw
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right ht0).1 hw)
end GlobalTheory.UnRepCheck
