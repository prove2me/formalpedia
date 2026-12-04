-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:19:52.559546+00:00
-- url     : https://prove2.me/submissions/60427ab0-aa94-43c9-b54c-0f1e22e5ba46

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
import Theorems.hex_10.hex_dc.Thm_PositivityTheory_Xgn_GermSystem_exists_cmp
import Theorems.hex_e7.hex_66.Thm_PositivityTheory_Xgn_GermSystem_Cmp_iso
import Theorems.hex_34.hex_21.Thm_PositivityTheory_Xgn_GermSystem_st_spec
import Theorems.hex_bd.hex_17.Thm_PositivityTheory_Xgn_GermSystem_genMap_comp
import Theorems.hex_19.hex_83.Thm_PositivityTheory_Xgn_GermSystem_exists_loc
import Theorems.hex_c1.hex_2e.Thm_PositivityTheory_Xgn_GermSystem_key_gen
import Theorems.hex_bc.hex_8d.Thm_PositivityTheory_Xgn_GermSystem_key_loc
import Theorems.hex_10.hex_4a.Thm_PositivityTheory_Xgn_GermSystem_key_dir
import Theorems.hex_8d.hex_6b.Thm_PositivityTheory_Xgn_GermSystem_lieM_dir
import Theorems.hex_2c.hex_c3.Thm_PositivityTheory_Xgn_GermSystem_lieM_act
import Theorems.hex_f4.hex_92.Thm_PositivityTheory_Xgn_GermSystem_exists_germ
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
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
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S S₂ S₃ : Type} [CommRing S] [CommRing S₂] [CommRing S₃] {x : Sp S ⟶ X0} {x₂ : Sp S₂ ⟶ X0}
  {x₃ : Sp S₃ ⟶ X0} {d : ℕ}
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X0}
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (hp : PowFns t) (ξ : Sp Ω ⟶ X0) :
    ∃ (d : ℕ) (M : LieModel t.G ξ (Fin d → Ω)), Nonempty (GermSys t ξ M) := by
  obtain ⟨d, ⟨g₀⟩⟩ := exists_germ hs hp ξ
  choose gK U hU hq using exists_loc hs hp g₀
  choose g hK using fun p => hq p p (hU p)
  choose φ ψ lam hc using fun p => exists_cmp g₀ (gK p)
  exact ⟨d, lieM g₀, ⟨
    { g₀ := g₀
      dir₀ := lieM_dir g₀
      act₀ := lieM_act g₀
      g := g
      BK := fun p => (gK p).B
      mapK := fun p => (hK p).map
      φ := fun p => (φ p).1
      ψ := fun p => (ψ p).1
      lam := lam
      iso := fun p => (hc p).iso hs hp
      dir := fun p l => key_dir (hK p) (hc p) l
      gen := fun p q h => key_gen hs hp (st_spec h) (genMap_comp p q h) (hK q) (hK p) (hc q) (hc p)
      loc := fun p => ⟨U p, hU p, fun q hqU => (hq p q hqU).elim fun _ hg' =>
        key_loc hs hp (hK q) hg' (hc q) (hc p)⟩ }⟩⟩
end PositivityTheory.Xgn.GermSystem
