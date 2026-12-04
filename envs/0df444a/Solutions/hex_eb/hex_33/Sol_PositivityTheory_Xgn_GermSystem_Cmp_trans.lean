-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.Cmp.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:48.224978+00:00
-- url     : https://prove2.me/submissions/b022cb3f-c61f-4cd9-b51b-c867216fe410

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
import Theorems.hex_be.hex_d7.Thm_PositivityTheory_Xgn_GermSystem_lin_inv
import Theorems.hex_b4.hex_21.Thm_PositivityTheory_Xgn_GermSystem_transH_comp
import Theorems.hex_e7.hex_66.Thm_PositivityTheory_Xgn_GermSystem_Cmp_iso
import Theorems.hex_3a.hex_9d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_VV_ext
import Theorems.hex_95.hex_c1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_VV_mul
import Theorems.hex_64.hex_63.Thm_GlobalTheory_ChartJet_ac_val
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_5d.hex_15.Thm_PositivityTheory_Xgn_GermSystem_LamEq_dL
import Theorems.hex_ac.hex_1f.Thm_PositivityTheory_Xgn_GermSystem_PP_coord
import Theorems.hex_0d.hex_26.Thm_PositivityTheory_Xgn_GermSystem_PP_inj
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_59.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_ac_val
import Theorems.hex_05.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_eq_ev
import Theorems.hex_17.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_genericPoints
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
namespace PositivityTheory.Xgn.GermSystem
namespace Cmp
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (hp : PowFns t) {g g₂ g₃ : GermAt t x d}
    {φ ψ φ' ψ' φ'' ψ'' : Q S d 1} {lam lam' lam'' : PS S 2 d} (c : Cmp g g₂ φ ψ lam) (c' : Cmp g₂ g₃ φ' ψ' lam')
    (c'' : Cmp g g₃ φ'' ψ'' lam'') : transH φ''.1 ψ''.1 lam'' = transH φ.1 ψ.1 lam ∘ₗ transH φ'.1 ψ'.1 lam' := by
  have e₁ : φ'' = ac φ φ' := PP_inj g fun m => by rw [← c''.hφ, ← PP_coord c.hφ, ← c'.hφ]
  have e₂ : ψ'' = ac ψ' ψ := PP_inj g₃ fun m => by rw [← c''.hψ, ← PP_coord c'.hψ, ← c.hψ]
  have e₃ : ∀ u : Q S d 2, ac φ'' u = ac φ (ac φ' u) := fun u => PP_inj g fun m => by
    rw [← PP_coord c''.hφ, ← PP_coord c.hφ, ← PP_coord c'.hφ]
  have e₄ : E2 lam'' (gen 0 : Q S d 2) (gen 1) =
      E2 lam' (gen 0) (gen 1) * E2 lam (ac φ' (gen 0)) (ac φ' (gen 1)) :=
    VV_ext (x0 := x) t.PP.isLB fun m y J hJ => by
      rw [VV_mul, c.hl.dL hJ, c'.hl.dL hJ, c''.hl.dL hJ, ← Units.val_mul, e₃, e₃, _root_.mul_assoc,
        inv_mul_cancel_left]
  rw [formalSeriesValueAtTwoPoints_genericPoints, formalSeriesValueAtTwoPoints_genericPoints, formalSeriesValueAtTwoPoints_eq_ev, ac_val, ac_val] at e₄
  rw [e₁, e₂, e₄, ac_val, ac_val]
  exact transH_comp φ'.2 ψ.2 (c.iso hs hp).ax (c'.iso hs hp).ax (lin_inv ψ'.2 (c'.iso hs hp).inv₁)
end Cmp
end PositivityTheory.Xgn.GermSystem
