-- Prove2me | solution 1 for GlobalTheory.GroupLikeDerivation.supNorm_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:10:47.029007+00:00
-- url     : https://prove2.me/submissions/f3581780-99de-4607-962b-4e0bcac3c9a6

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Theorems.hex_a8.hex_8e.Thm_GlobalTheory_GroupLikeDerivation_le_supNorm
import Theorems.hex_b8.hex_55.Thm_GlobalTheory_GroupLikeDerivation_supNorm_nonneg
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_GroupLikeDerivation_supNorm_le_of_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {M : Type} [AddCommGroup M] [Module ↥(intO C) M]
namespace GlobalTheory.GroupLikeDerivation
theorem _root_.solution [Module.Finite ↥(intO C) M] (f g : WithConv (M →ₗ[↥(intO C)] C))
    (h : WithConv (M ⊗[↥(intO C)] M →ₗ[↥(intO C)] C))
    (hh : ∀ a b, h.ofConv (a ⊗ₜ b) = f.ofConv a * g.ofConv b) :
    supNorm h = supNorm f * supNorm g := by
  apply le_antisymm
  · refine supNorm_le_of_tmul (mul_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun a b => ?_
    rw [hh, norm_mul]
    exact mul_le_mul (le_supNorm f _) (le_supNorm g _) (norm_nonneg _) (supNorm_nonneg _)
  · rw [supNorm.eq_1 f, Real.iSup_mul_of_nonneg (supNorm_nonneg g)]
    refine ciSup_le fun a => ?_
    rw [supNorm.eq_1 g, Real.mul_iSup_of_nonneg (norm_nonneg _)]
    refine ciSup_le fun b => ?_
    rw [← norm_mul, ← hh]
    exact le_supNorm h _
end GlobalTheory.GroupLikeDerivation
