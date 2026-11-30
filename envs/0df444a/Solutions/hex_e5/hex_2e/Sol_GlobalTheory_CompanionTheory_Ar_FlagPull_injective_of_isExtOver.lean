-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.injective_of_isExtOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:26:56.372654+00:00
-- url     : https://prove2.me/submissions/28e5f37f-d90a-4e8d-91e8-8fa86979ce1f

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {Ω Ω' E F O : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F] [Module Ω' F]
  [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {i : Ω →+* Ω'} {j : E →+ F} (hj : IsExtOver i j) : Function.Injective j := by
  refine (injective_iff_map_eq_zero j).2 fun x hx => ?_
  by_contra h0
  have h1 : LinearIndependent Ω (fun _ : Fin 1 => x) := linearIndependent_unique_iff.2 h0
  exact (hj.2 1 _ h1).ne_zero 0 hx
end GlobalTheory.CompanionTheory.Ar.FlagPull
