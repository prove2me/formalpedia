-- Prove2me | solution 2 for GroundTheory.Global.Modulus.classGroupEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:44.303389+00:00
-- url     : https://prove2.me/submissions/a32f708f-fa44-4e07-b449-0320afa2d1c8

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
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
theorem solution (I : (one : Modulus K).coprimeIdeals) :
    classGroupEquiv (QuotientGroup.mk I) = ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
