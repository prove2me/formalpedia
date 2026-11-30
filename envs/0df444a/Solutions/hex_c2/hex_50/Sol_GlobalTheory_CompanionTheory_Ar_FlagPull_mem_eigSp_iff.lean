-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.mem_eigSp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:29.86327+00:00
-- url     : https://prove2.me/submissions/ea923479-52ec-401d-b57f-ffae8b110bf7

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_e5.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_injective_of_isExtOver
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp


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
theorem _root_.solution {i : Ω →+* Ω'} {j : E →+ F} (hj : IsExtOver i j) (ρ : O →+* Module.End Ω E)
    (ρ' : O →+* Module.End Ω' F) (σ : O →+* Ω) (hρ : ∀ a w, j (ρ a w) = ρ' a (j w)) (w : E) :
    j w ∈ eigSp ρ' (i.comp σ) ↔ w ∈ eigSp ρ σ := by
  have key : ∀ a, j (ρ a w - σ a • w) = ρ' a (j w) - i (σ a) • j w := fun a => by
    rw [map_sub, hρ, hj.1]
  simp only [eigSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, RingHom.comp_apply]
  refine forall_congr' fun a => ?_
  rw [← key]
  exact map_eq_zero_iff j (injective_of_isExtOver hj)
end GlobalTheory.CompanionTheory.Ar.FlagPull
