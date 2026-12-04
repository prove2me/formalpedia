-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.stdLat_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:33.683538+00:00
-- url     : https://prove2.me/submissions/4db30551-af04-4dc5-8823-44beffaae53c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Definitions.hex_7d.hex_44.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CompListProd
import Definitions.hex_53.hex_35.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdChart
import Definitions.hex_94.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdFrame
import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_61.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_EqMulInversePow
import Theorems.hex_4b.hex_62.Thm_PositivityTheory_Xgn_GermSystem_transH_surj
import Theorems.hex_08.hex_39.Thm_PositivityTheory_Xgn_GermSystem_transH_map
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
open PositivityTheory.HtPt.Ca
variable {R R' : Type} [CommRing R] [CommRing R'] {d : ℕ}
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution {Ω : Type} [Field Ω] (f : R →+* Ω) {φ ψ : Pt R 1 d} (lam : PS R 2 d)
    (hi : lin φ 1 * lin ψ 1 = 1) (T : ((Fin d → Ω) × (Fin d → Ω)) →ₗ[Ω] (Fin d → Ω) × (Fin d → Ω)) :
    stdLat f.range (T ∘ₗ transH (fun i => MvPowerSeries.map f (φ i)) (fun i => MvPowerSeries.map f (ψ i))
      (MvPowerSeries.map f lam)) = stdLat f.range T := by
  unfold stdLat
  congr 1
  ext y
  constructor
  · rintro ⟨y₀, h, rfl⟩
    choose a ha using fun i => (h i).1
    choose b hb using fun i => (h i).2
    have e : y₀ = (fun i => f ((a, b).1 i), fun i => f ((a, b).2 i)) :=
      Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)
    refine ⟨_, ?_, rfl⟩
    rw [e, transH_map]
    exact fun i => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨y₀, h, rfl⟩
    choose a ha using fun i => (h i).1
    choose b hb using fun i => (h i).2
    obtain ⟨w, hw⟩ := transH_surj lam hi (a, b)
    refine ⟨(fun i => f (w.1 i), fun i => f (w.2 i)), fun i => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    rw [LinearMap.comp_apply, transH_map, hw]
    exact congrArg T (Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm))
end PositivityTheory.Xgn.GermSystem
