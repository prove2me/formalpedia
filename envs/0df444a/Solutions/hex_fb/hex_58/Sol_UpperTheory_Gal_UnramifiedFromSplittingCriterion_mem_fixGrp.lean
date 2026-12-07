-- Prove2me | solution 1 for UpperTheory.Gal.UnramifiedFromSplittingCriterion.mem_fixGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:07.122023+00:00
-- url     : https://prove2.me/submissions/0a03ea7c-b0e6-4d00-94e7-8df3dc931ce1

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {K : Type} [Field K] [Algebra K Ω] {g : G F Ω} :
    g ∈ fixGrp F Ω K ↔ Fixes K g := Iff.rfl
end UpperTheory.Gal.UnramifiedFromSplittingCriterion
