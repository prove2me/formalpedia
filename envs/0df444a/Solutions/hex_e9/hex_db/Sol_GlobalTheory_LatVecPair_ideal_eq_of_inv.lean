-- Prove2me | solution 1 for GlobalTheory.LatVecPair.ideal_eq_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:21.025631+00:00
-- url     : https://prove2.me/submissions/f8ceb8ff-037d-4483-9abf-30363ee2015d

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_3f.hex_c7.Thm_GlobalTheory_LatVecPair_mem_inv_coe_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {𝔞 𝔟 : Ideal (𝓞 E)} (ha : 𝔞 ≠ ⊥) (hb : 𝔟 ≠ ⊥)
    (h : ∀ c : E, (∀ t ∈ 𝔟, (t : E) * c ∈ (algebraMap (𝓞 E) E).range) ↔
      ∀ t ∈ 𝔞, (t : E) * c ∈ (algebraMap (𝓞 E) E).range) : 𝔞 = 𝔟 := by
  have h' : ((𝔞 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ = ((𝔟 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
    ext c
    rw [mem_inv_coe_iff ha, mem_inv_coe_iff hb]
    exact (h c).symm
  exact FractionalIdeal.coeIdeal_injective (inv_inj.mp h')
end GlobalTheory.LatVecPair
