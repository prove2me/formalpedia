-- Prove2me | solution 1 for GlobalTheory.T.different_ideal_automorphism_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:10:43.717441+00:00
-- url     : https://prove2.me/submissions/f78939d4-61d1-4512-93d6-2ee48ca9b382

import Mathlib
import Definitions.hex_de.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentIdealAutomorphismInvariant
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_7b.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentIdealAutomorphismInvariantStatement
import Theorems.hex_f1.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_mem_differentIdeal_ringEquiv_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (s : 𝓞 E ≃+* 𝓞 E) (d : 𝓞 E), s d ∈ differentIdeal ℤ (𝓞 E) ↔ d ∈ differentIdeal ℤ (𝓞 E) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.mem_differentIdeal_ringEquiv_iff | exact GlobalTheory.CompanionTheory.Ar.mem_differentIdeal_ringEquiv_iff | (intros; apply GlobalTheory.CompanionTheory.Ar.mem_differentIdeal_ringEquiv_iff <;> assumption)
end _root_.GlobalTheory.T
