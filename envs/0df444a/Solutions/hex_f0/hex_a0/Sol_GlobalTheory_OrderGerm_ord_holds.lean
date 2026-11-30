-- Prove2me | solution 1 for GlobalTheory.OrderGerm.ord_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:38:27.874608+00:00
-- url     : https://prove2.me/submissions/a1b357ce-923e-47bf-a606-3594e3273691

import Mathlib
import Definitions.hex_f8.hex_b5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_OrdStatement
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_72.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetDUnique
import Theorems.hex_de.hex_38.Thm_GlobalTheory_OrderGerm_jetD_twist
import Theorems.hex_b4.hex_48.Thm_GlobalTheory_OrderGerm_jetD_unique
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_95.hex_7d.Thm_Formalism_L2_Pj_isFrame_iff
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_3e.hex_ed.Thm_Formalism_L2_Pj_isPrim_iff
import Theorems.hex_78.hex_c4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_glob
import Theorems.hex_8f.hex_56.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_expActOf_of
import Theorems.hex_da.hex_c2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frFixB_of
import Theorems.hex_33.hex_a8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frRatio_holds
import Theorems.hex_fd.hex_dd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_frTruncFix_of
import Theorems.hex_49.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_germSt_holds
import Theorems.hex_1f.hex_69.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_harmInv_of
import Theorems.hex_0f.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_linEigSt_holds
import Theorems.hex_7f.hex_cd.Thm_GlobalTheory_SemiRigid_globalFns
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.OrderGerm
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix3
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.OrderGerm
theorem _root_.solution : OrdStatement := by
  intro E _ _ _ H Dw l Xo c _ nab hnab S _ _ _ y C k n D F f hf a P hP hD
  have hs := hnab.1
  obtain ⟨C₀, hex, hpin⟩ := hnab.2 S y
  choose f₀ hf₀ using fun b => hex k (F b)
  obtain ⟨e', hfr, hrig, cc, hT, -, hsym, hbal, hu⟩ :=
    frFixB_of (frTruncFix_of frRatio_holds) linEigSt_holds E H Dw l Xo c hs S y C
  have hgerm : ∀ b, ∃ g, IsGerm y C.d C.x C.B.A.act e' C.wP k (F b) g := fun b => by
    obtain ⟨g, hg⟩ := germSt_holds E H Xo.X Xo.univ.t S y.x C.d C.B.G.F C.B.A.act (Lt1 Dw)
      (fun ℓ => y.u ℓ.1 ℓ.2) C.uvec C.x C.B.ph1 C.B.ph2 C.B.sy C.B.ad e' C.wP
      ((isChart_iff y C.d _ _ _ _).1 C.chart) ((isFrame_iff y C.d _ _ _ _ _ _ _ _).1 hfr) ((isPrim_iff _).1 C.prim)
      (fun m => hT m) k (F b)
    exact ⟨g, (isGerm_iff y C.d _ _ _ _ _ _ _).2 hg⟩
  choose g hg using hgerm
  have h₁ : chartVal C k g P = chartVal C k f P :=
    harmInv_of (expActOf_of linEigSt_holds) E H Dw l Xo c hs S y C (cc D) (hsym D) (hbal D) k n D f g
      (fun b => jetD_unique y C.d C.x C.B.A.act e' C.wP k (F b) D _ _ (hg b D)
        (jetD_twist y C e' D (cc D) (hu D) k (F b) (f b) (hf b))) a P hP hD
  have h₂ := chartIndep2_of_glob GlobalTheory.SemiRigid.globalFns E H Dw l Xo c hs S y
    { C with e := e', frame := hfr, rig0 := hrig } C₀ k n F g f₀ hg hf₀ a P hP
  refine h₁.symm.trans (h₂.trans ?_)
  refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
  exact (hpin k (F b) (f₀ b) (hf₀ b) (colOf m b)).symm
end GlobalTheory.OrderGerm
