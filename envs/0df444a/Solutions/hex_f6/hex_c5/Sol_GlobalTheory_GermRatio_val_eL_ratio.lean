-- Prove2me | solution 1 for GlobalTheory.GermRatio.val_eL_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:16.026316+00:00
-- url     : https://prove2.me/submissions/fb62d082-151c-466f-9502-77199564e737

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCongr
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Definitions.hex_ee.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCastProdAlong
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_fd.hex_32.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_sL_trunc
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermRatio
open GlobalTheory.BoxFamily GlobalTheory.PowGerm.FrameN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V]
namespace GlobalTheory.GermRatio
theorem _root_.solution {t : SAB H (Sp V)} {d : ℕ} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {FT : Fin d → PS V 2 d}
    {act : 𝓞 E → Fin d → PS V 1 d} {tg : Fin d → (Sp (DualNumber V) ⟶ t.G.left)} {uv : Fin d → Fin d → V}
    (hch : IsChartG t (𝟙 (Sp V)) d FT act tg uv x) (wP : PrimTyG t) (e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m)
    (m : ℕ) (U : (Jet V (Fin 2 × Fin d) m)ˣ)
    (hU : LB.Gen.Corr t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ (e (m + 1))
      (homAt (𝟙 (Sp V)) (jetTrunc : Jet V (Fin 2 × Fin d) (m + 1) →ₐ[V] _)).left) (scaleGenG t _ _ (unitΓ U) (e m)))
    (L : LB t.G.left) (h : t.PP.L = L) {Z : Scheme.{0}} (r : Z ⟶ (jOG (𝟙 (Sp V)) d m 1).left) (y : Z) (J)
    (hJ : Good L y J) :
    val (genCast h _ _ (eLG t (𝟙 (Sp V)) d x act e wP (m + 1))) (r ≫ (GermD.ρT (𝟙 (Sp V)) d m).left) y J =
      gm (r ≫ (homAt (𝟙 (Sp V)) (GermD.sL m (act H.w0))).left) y ⊤ (unitΓ U) *
        val (genCast h _ _ (eLG t (𝟙 (Sp V)) d x act e wP m)) r y J := by
  subst h
  have hx : (GermD.ρT (𝟙 (Sp V)) d m).left ≫ (x (m + 1)).left = (x m).left := by
    rw [← Over.comp_left, hch.trunc m]
  have hs : (GermD.ρT (𝟙 (Sp V)) d m).left ≫ (homAt (𝟙 (Sp V)) (GermD.sL (m + 1) (act H.w0))).left =
      (homAt (𝟙 (Sp V)) (GermD.sL m (act H.w0))).left ≫
        (homAt (𝟙 (Sp V)) (jetTrunc : Jet V (Fin 2 × Fin d) (m + 1) →ₐ[V] _)).left := by
    rw [← Over.comp_left, ← Over.comp_left, GermD.homAt_comp, GermD.homAt_comp, GermD.sL_trunc]
  refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (congrArg (_ * ·) (val_mul hJ _ _ _).symm))
  rw [mul_left_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · exact (val_pull hJ wP _ _).trans ((congrArg (fun s => val wP s y J)
      ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hx))).trans (val_pull hJ wP _ _).symm)
  · exact (val_pull hJ (e (m + 1)) _ _).trans ((congrArg (fun s => val (e (m + 1)) s y J)
      ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hs).trans (Category.assoc _ _ _).symm))).trans
      ((val_pull hJ (e (m + 1)) _ _).symm.trans ((val_corr hJ hU _).trans
        ((GermB.val_scale t _ _ _ _ _ y J hJ).trans (congrArg (_ * ·) (val_pull hJ (e m) _ _).symm)))))
end GlobalTheory.GermRatio
