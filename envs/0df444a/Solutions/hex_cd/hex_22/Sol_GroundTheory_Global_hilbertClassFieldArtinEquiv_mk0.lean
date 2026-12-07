-- Prove2me | solution 1 for GroundTheory.Global.hilbertClassFieldArtinEquiv_mk0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:27.996456+00:00
-- url     : https://prove2.me/submissions/b3b90d3a-2fea-4d0c-a5f4-027737027c40

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Theorems.hex_d2.hex_c8.Thm_GroundTheory_Global_Modulus_classGroupEquiv_primeClass
import Theorems.hex_b1.hex_98.Thm_GroundTheory_Global_Modulus_rayClassArtinEquiv_primeClass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 (hilbertClassField K Ω))) [w.asIdeal.LiesOver v.asIdeal] :
    hilbertClassFieldArtinEquiv K Ω
        (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) =
      arithFrobAt (𝓞 K) (hilbertClassField K Ω ≃ₐ[K] hilbertClassField K Ω) w.asIdeal := by
  change (Modulus.one : Modulus K).rayClassArtinEquiv Ω (Modulus.classGroupEquiv.symm
    (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) = _
  rw [← Modulus.classGroupEquiv_primeClass v, MulEquiv.symm_apply_apply]
  exact (Modulus.one : Modulus K).rayClassArtinEquiv_primeClass Ω (Modulus.not_dvd_one_ideal v) w
end GroundTheory.Global
