-- Prove2me | solution 1 for GlobalTheory.T.dual_map_of_field_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:21:15.41204+00:00
-- url     : https://prove2.me/submissions/c3e87c41-ef1d-40a2-9144-041b8b823071

import Mathlib
import Definitions.hex_c9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapOfFieldExtension
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_06.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapOfFieldExtensionStatement
import Theorems.hex_5b.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_DualExt_dual_ext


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
theorem _root_.solution : ∀ (Ω Ω' : Type) [Field Ω] [Field Ω'] (i : Ω →+* Ω') (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V'] (j : V →+ V'), IsExtOver i j → Submodule.span Ω' (Set.range j) = ⊤ → ∃ jd : Module.Dual Ω V →+ Module.Dual Ω' V', ∀ w e, jd w (j e) = i (w e) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.DualExt.dual_ext | exact GlobalTheory.CompanionTheory.Ar.DualExt.dual_ext | (intros; apply GlobalTheory.CompanionTheory.Ar.DualExt.dual_ext <;> assumption)
end _root_.GlobalTheory.T
