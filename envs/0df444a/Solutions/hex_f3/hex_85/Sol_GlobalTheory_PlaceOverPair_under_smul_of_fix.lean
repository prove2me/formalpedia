-- Prove2me | solution 1 for GlobalTheory.PlaceOverPair.under_smul_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:41.304509+00:00
-- url     : https://prove2.me/submissions/b8d72fc1-4baa-40dd-b044-2c37518fa175

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair
namespace GlobalTheory.PlaceOverPair
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra K E]
    (σ : E ≃ₐ[ℚ] E) (h : ∀ x : K, σ (algebraMap K E x) = algebraMap K E x) (I : Ideal (𝓞 E)) :
    (σ • I).under (𝓞 K) = I.under (𝓞 K) := by
  ext x
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : σ⁻¹ • algebraMap (𝓞 K) (𝓞 E) x = algebraMap (𝓞 K) (𝓞 E) x := by
    rw [inv_smul_eq_iff]
    apply Subtype.val_injective
    exact (h x).symm
  rw [this]
end GlobalTheory.PlaceOverPair
