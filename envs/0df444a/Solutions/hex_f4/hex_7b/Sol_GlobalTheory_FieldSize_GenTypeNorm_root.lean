-- Prove2me | solution 1 for GlobalTheory.FieldSize.GenTypeNorm.root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:27:40.145707+00:00
-- url     : https://prove2.me/submissions/52bd42a4-8b8f-41ae-9115-a5d938b725ec

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize
import Theorems.hex_4c.hex_91.Thm_GlobalTheory_FieldSize_typeNormMod_pow
import Theorems.hex_82.hex_03.Thm_GlobalTheory_Mem_extendIdealHom_fg
import Theorems.hex_0e.hex_5a.Thm_GlobalTheory_Mem_fg_prod_pow
import Theorems.hex_39.hex_29.Thm_GlobalTheory_submodule_eq_span_of_pow_eq_span_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.Mem
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
variable {E : Type} [Field E] [NumberField E] (r : (E →+* ℂ) → ℕ) (n : ℕ)
variable {r n}
namespace GlobalTheory.FieldSize
namespace GenTypeNorm
theorem _root_.solution {K : IntermediateField ℚ ℂ} [NumberField K] (hK : ∀ (τ : E →+* ℂ) x, τ x ∈ K)
    {I : Ideal (𝓞 E)} {β : K} {k : ℕ} (hk : 0 < k) (hβ : β ≠ 0) (h : GenTypeNorm r n K (β ^ k) (I ^ k)) :
    GenTypeNorm r n K β I := by
  refine ⟨?_, fun σ => ?_⟩
  · refine (GlobalTheory.submodule_eq_span_of_pow_eq_span_pow K _ β k hk hβ ?_ ?_).symm
    · rw [typeNormMod_eq K hK]
      exact fg_prod_pow _ _ _ fun τ => extendIdealHom_fg _ _
    · rw [← typeNormMod_pow K hK, h.1]
  · have := h.2 σ
    rw [map_pow, map_pow, norm_pow, Nat.cast_pow, ← pow_mul, ← pow_mul,
      mul_comm _ 2, mul_comm _ n, pow_mul, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 this
end GenTypeNorm
end GlobalTheory.FieldSize
