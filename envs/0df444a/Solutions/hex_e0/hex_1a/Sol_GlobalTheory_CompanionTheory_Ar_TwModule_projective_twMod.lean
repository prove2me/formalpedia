-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwModule.projective_twMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:05.886273+00:00
-- url     : https://prove2.me/submissions/3f0d4af7-fdef-4f65-9868-0022261d8fe7

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
import Theorems.hex_37.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_TwModule_twOut_twIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
namespace GlobalTheory.CompanionTheory.Ar.TwModule
theorem _root_.solution [Module.Finite O L] [Module.Projective O L] : Module.Projective O (TwMod s L) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O L
  obtain ⟨r, hr⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact Module.Projective.of_split (twIn s L r) (twOut s L f)
    (LinearMap.ext (twOut_twIn s L f r hr))
end GlobalTheory.CompanionTheory.Ar.TwModule
