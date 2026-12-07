-- Prove2me | solution 1 for GroundTheory.Global.Modulus.classGroupEquiv_primeClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:53.124691+00:00
-- url     : https://prove2.me/submissions/658297e5-a569-4de5-a04b-aa130ed4742e

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Theorems.hex_f7.hex_70.Thm_GroundTheory_Global_Modulus_classGroupEquiv_mk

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
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
namespace GroundTheory.Global.Modulus
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    classGroupEquiv (one.primeClass (not_dvd_one_ideal v)) =
      ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by
  rw [primeClass, classGroupEquiv_mk, ← ClassGroup.mk_mk0 (K := K)]
  congr 1
end GroundTheory.Global.Modulus
