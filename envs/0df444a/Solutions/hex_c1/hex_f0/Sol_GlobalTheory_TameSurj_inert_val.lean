-- Prove2me | solution 1 for GlobalTheory.TameSurj.inert_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:16.319518+00:00
-- url     : https://prove2.me/submissions/bd5b73b3-4f4c-42f9-851c-716195760e10

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_85.hex_75.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_IsFrobAtMulOfMemInertiaGroup
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_a8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfInteger
import Definitions.hex_45.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRoot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_dc.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_mem_inertiaGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open GlobalTheory GlobalTheory.TameSurj
variable {Ω : Type} [Field Ω]
open ReciprocityTheory.DiscreteGroups.GlobalClassField
namespace GlobalTheory.TameSurj
theorem _root_.solution {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [Algebra L Ω]
    {A : ValuationSubring Ω} {τ : L ≃ₐ[E] L} (hτ : τ ∈ inertiaGroup E L (primeOf (L := L) A)) (x : 𝓞 L) :
    A.valuation (algebraMap L Ω (τ x) - algebraMap L Ω x) < 1 := by
  have h := mem_inertiaGroup.mp hτ x
  rw [mem_primeOf] at h
  have e : ((galRestrict (𝓞 E) E L (𝓞 L) τ x - x : 𝓞 L) : L) = τ x - x := by
    change algebraMap (𝓞 L) L (_ - x) = _
    rw [map_sub, algebraMap_galRestrict_apply]
  rw [e, map_sub] at h
  exact h
end GlobalTheory.TameSurj
