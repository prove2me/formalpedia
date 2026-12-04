-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.maximalAbelianExtension_eq_adjoin_rootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:34.805151+00:00
-- url     : https://prove2.me/submissions/b260a557-42d7-4bef-85bd-3fc7480c4ed8

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Theorems.hex_9c.hex_63.Thm_GroundTheory_LocalField_Padic_exists_le_adjoin_rootsOfUnity
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_7a.hex_09.Thm_GroundTheory_LocalField_exists_finite_abelian_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
open Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosed Ω] [Algebra.IsSeparable ℚ_[p] Ω]
variable (Ω)
namespace GroundTheory.LocalField.Padic
theorem _root_.solution :
    maximalAbelianExtension ℚ_[p] Ω = adjoin ℚ_[p] {ζ : Ω | ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1} := by
  have : IsSepClosure ℚ_[p] Ω := ⟨inferInstance, inferInstance⟩
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨L, _, _, hyL⟩ := exists_finite_abelian_mem hy
    obtain ⟨N, hN, h⟩ := exists_le_adjoin_rootsOfUnity p L
    refine (h.trans (adjoin.mono _ _ _ ?_)) hyL
    intro ζ hζ
    exact ⟨N, hN, hζ⟩
  · rw [adjoin_le_iff]
    rintro ζ ⟨n, hn, hζn⟩
    have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hζn⟩
    have : NeZero (orderOf ζ) := ⟨(orderOf_pos_iff.2 hfin).ne'⟩
    have hζ : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
    have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[p]
    have := IsCyclotomicExtension.isAbelianGalois {orderOf ζ} ℚ_[p] ℚ_[p]⟮ζ⟯
    have : FiniteDimensional ℚ_[p] ℚ_[p]⟮ζ⟯ := adjoin.finiteDimensional
      (IsIntegral.of_pow hn (by rw [hζn]; exact isIntegral_one))
    exact le_maximalAbelianExtension ℚ_[p]⟮ζ⟯ (mem_adjoin_simple_self ℚ_[p] ζ)
end GroundTheory.LocalField.Padic
