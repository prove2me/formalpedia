-- Prove2me | solution 1 for GlobalTheory.TInv.exists_sl2_scalar_mod_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:58.056702+00:00
-- url     : https://prove2.me/submissions/d6d5c439-1768-46d4-89fe-4a388d02f319

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.TInv
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
namespace GlobalTheory.TInv
theorem _root_.solution (A₁ A₂ : ℕ) (hcop : Nat.Coprime A₁ A₂) :
    ∃ δ : SL(2, ℤ), (A₁ : ℤ) ∣ δ 0 0 - 1 ∧ (A₁ : ℤ) ∣ δ 1 1 - 1 ∧ ((A₁ : ℤ) * A₂) ∣ δ 1 0 ∧
      ((A₁ : ℤ) * A₂) ∣ δ 0 1 ∧ (A₂ : ℤ) ∣ δ 0 0 + 1 ∧ (A₂ : ℤ) ∣ δ 1 1 + 1 ∧ ((A₁ : ℤ) * A₂) ∣ δ 0 0 - δ 1 1 := by
  obtain ⟨u, v, huv⟩ : IsCoprime ((A₁ : ℤ) ^ 2) ((A₂ : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).pow
  refine ⟨⟨!![v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2, (A₁ : ℤ) * A₂;
      -4 * u * v * ((A₁ : ℤ) * A₂), v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2], ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination (u * (A₁ : ℤ) ^ 2 + v * (A₂ : ℤ) ^ 2 + 1) * huv
  · exact ⟨-2 * u * A₁, by
      show v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2 - 1 = _
      linear_combination huv⟩
  · exact ⟨-2 * u * A₁, by
      show v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2 - 1 = _
      linear_combination huv⟩
  · exact ⟨-4 * u * v, by
      show -4 * u * v * ((A₁ : ℤ) * A₂) = _
      ring⟩
  · exact ⟨1, by
      show (A₁ : ℤ) * A₂ = _
      ring⟩
  · exact ⟨2 * v * A₂, by
      show v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2 + 1 = _
      linear_combination (-1 : ℤ) * huv⟩
  · exact ⟨2 * v * A₂, by
      show v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2 + 1 = _
      linear_combination (-1 : ℤ) * huv⟩
  · exact ⟨0, by
      show v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2 - (v * (A₂ : ℤ) ^ 2 - u * (A₁ : ℤ) ^ 2) = _
      ring⟩
end GlobalTheory.TInv
