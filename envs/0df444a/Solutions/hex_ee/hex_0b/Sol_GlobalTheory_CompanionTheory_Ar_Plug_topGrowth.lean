-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.topGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:24:36.300917+00:00
-- url     : https://prove2.me/submissions/e876ff8e-3a6e-4f68-926c-735f613f1bf1

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightCountStatement
import Definitions.hex_49.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormHeightEstimateStatement
import Definitions.hex_ff.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompatStatement
import Definitions.hex_b8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSectionsCuspLawsStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_be.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormDegreeBound
import Theorems.hex_35.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TopGrowth_exists_intWeight_of_regDominant
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TopGrowth_flagDeg_reW_mul
import Theorems.hex_ca.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TopGrowth_regDominant_reW
import Theorems.hex_2d.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TopGrowth_vdm_inst
import Theorems.hex_e1.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Plug_TopGrowth_volL_eq_of_growth
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_CompHt_strictAnti_stdWt
import Theorems.hex_f6.hex_ef.Thm_GlobalTheory_CompHt_vdm_pos
import Theorems.hex_1a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Plug_regDominant_reW
import Theorems.hex_3c.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Top_flagDeg_eq_weyl
import Theorems.hex_ef.hex_bc.Thm_GlobalTheory_CompanionTheory_Relay_uniform_norm_height_count
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cc.hex_d2.Thm_GlobalTheory_T_growthOn_le_vol_mul_flagDeg
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_T_uniform_norm_height_count
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_UnifPoint_div_eq_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
open TopGrowth
namespace GlobalTheory.CompanionTheory.Ar.Plug
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.Pub.NefRR → Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c), CompLaws U h e → ∀ x : ℝ, (∀ σ, GoodEmb c σ → ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x) → ∀ (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (Dw.p + Dw.q)) (o : Top.GoodOrigin Y T) (κ : Comp Xo c ≃ T.Comp) (II : IntersectionSystem), CompOf o.toTowerOrigin κ → IsFullIntersectionSystem II → T.Proportional → T.T1 II → (∀ (Z : Comp Xo c) (u : GlobalTheory.AllWt.Weight Dw), (∀ τ, StrictAnti (u τ)) → GlobalTheory.CompHt.growthOn U Z (GlobalTheory.AllWt.wtOf Dw u 0) = ENNReal.ofReal (GlobalTheory.CompHt.topDeg U Z u) ∧ GlobalTheory.CompHt.topDeg U Z u = T.vol (κ Z) * Top.flagDeg (reW u) ∧ 0 < GlobalTheory.CompHt.topDeg U Z u) ∧ (∀ Z, 0 < GlobalTheory.CompHt.vZero U Z) ∧ (T.VolEq → ∀ Z Z', GlobalTheory.CompHt.vZero U Z = GlobalTheory.CompHt.vZero U Z') ∧ ∀ (Z : Comp Xo c) (a : WZ E), Top.RegDominant (towerWt Dw a) → volL U h a Z (Top.dimFl (CMType H) (Dw.p + Dw.q)) = T.vol (κ Z) * Top.flagDeg (towerWt Dw a) := by
  intro hRR hG E _ _ _ H Dw l Xo c r U h e hL x hx Y _ T o κ II hC hF hP hT1
  have hgr : ∀ (Z : Comp Xo c) (u : GlobalTheory.AllWt.Weight Dw), (∀ τ, StrictAnti (u τ)) →
      GlobalTheory.CompHt.growthOn U Z (GlobalTheory.AllWt.wtOf Dw u 0) = ENNReal.ofReal (T.vol (κ Z) * Top.flagDeg (reW u)) :=
    fun Z u hu => le_antisymm
      (GlobalTheory.T.growthOn_le_vol_mul_flagDeg hRR hG E H Dw l Xo c r U h e hL x hx Y T o κ II hC hF hP hT1 Z u hu)
      (GlobalTheory.T.uniform_norm_height_count hRR hG E H Dw l Xo c r U h e hL x hx Y T o κ II hC hF hP hT1 Z u hu)
  have hfd : ∀ u : GlobalTheory.AllWt.Weight Dw, (∀ τ, StrictAnti (u τ)) → 0 < Top.flagDeg (reW u) :=
    fun u hu => (Top.flagDeg_eq_weyl _ _ _).2.1 (TopGrowth.regDominant_reW hu)
  have hvol : ∀ Z, 0 < T.vol (κ Z) := fun Z => hP.1 _
  have hs : ∀ τ, StrictAnti ((GlobalTheory.CompHt.stdWt (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) : GlobalTheory.AllWt.Weight Dw) τ) :=
    fun τ => GlobalTheory.CompHt.strictAnti_stdWt τ
  have hvs : (0 : ℝ) < ((GlobalTheory.CompHt.vdm (GlobalTheory.CompHt.stdWt (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) : GlobalTheory.AllWt.Weight Dw) : ℤ) : ℝ) :=
    Int.cast_pos.2 (GlobalTheory.CompHt.vdm_pos hs)
  have hvZ : ∀ Z, GlobalTheory.CompHt.vZero U Z = T.vol (κ Z) *
      Top.flagDeg (reW (GlobalTheory.CompHt.stdWt (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) : GlobalTheory.AllWt.Weight Dw)) /
      ((GlobalTheory.CompHt.vdm (GlobalTheory.CompHt.stdWt (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) : GlobalTheory.AllWt.Weight Dw) : ℤ) : ℝ) := by
    intro Z
    rw [GlobalTheory.CompHt.vZero, hgr Z _ hs, ENNReal.toReal_ofReal (mul_pos (hvol Z) (hfd _ hs)).le, TopGrowth.vdm_inst]
  have htop : ∀ Z (u : GlobalTheory.AllWt.Weight Dw), GlobalTheory.CompHt.topDeg U Z u = T.vol (κ Z) * Top.flagDeg (reW u) := by
    intro Z u
    have hr := TopGrowth.flagDeg_reW_mul u (GlobalTheory.CompHt.stdWt (GlobalTheory.AllWt.Psi H) (Dw.p + Dw.q) : GlobalTheory.AllWt.Weight Dw)
    rw [GlobalTheory.CompHt.topDeg, TopGrowth.vdm_inst, hvZ Z, div_mul_eq_mul_div, div_eq_iff hvs.ne']
    linear_combination (-(T.vol (κ Z))) * hr
  refine ⟨fun Z u hu => ⟨?_, htop Z u, ?_⟩, fun Z => ?_, fun hV Z Z' => ?_, fun Z a ha => ?_⟩
  · rw [hgr Z u hu, htop Z u]
  · rw [htop Z u]; exact mul_pos (hvol Z) (hfd u hu)
  · rw [hvZ Z]; exact div_pos (mul_pos (hvol Z) (hfd _ hs)) hvs
  · rw [hvZ Z, hvZ Z', hV (κ Z) (κ Z')]
  · obtain ⟨u, hu, hreW, hW⟩ := TopGrowth.exists_intWeight_of_regDominant E H Dw a ha
    have hgrowth := hgr Z u hu
    rw [hreW] at hgrowth
    exact TopGrowth.volL_eq_of_growth hL Z a u hW (mul_pos (hvol Z) ((Top.flagDeg_eq_weyl _ _ _).2.1 ha)).le hgrowth
end GlobalTheory.CompanionTheory.Ar.Plug
