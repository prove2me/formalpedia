-- Prove2me | solution 1 for GlobalTheory.TorusTangent.dlog_of_letBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:35:21.342695+00:00
-- url     : https://prove2.me/submissions/06861691-d9ce-4adb-a13a-f26fee2d8ea0

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_TorusTangent_gm_spMap
import Theorems.hex_ed.hex_d5.Thm_GlobalTheory_TorusTangent_fst_inl
import Theorems.hex_97.hex_1c.Thm_GlobalTheory_TorusTangent_gm_mem_constU
import Theorems.hex_e3.hex_2e.Thm_GlobalTheory_TorusTangent_dlog_of_constU
import Theorems.hex_36.hex_37.Thm_GlobalTheory_TorusTangent_gm_linCombIso
import Theorems.hex_5c.hex_bd.Thm_P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58
import Theorems.hex_5a.hex_64.Thm_GlobalTheory_TorusTangent_b_zero_of_letBC
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {D : Out.DegPre A} {D₁ : Out.DegPre A'}
  {f : A →+* A'}
namespace GlobalTheory.TorusTangent
theorem _root_.solution [IsLocalRing (DualNumber A)] [IsLocalRing (DualNumber A')] (p : Out.IsPullDeg f D D₁)
    {ν : Out.GtPt D (epsR A)} {ν₁ : Out.GtPt D₁ (epsR A')} (hb : ν.b = Out.DegPre.zeroT D (epsR A)) (h : LetBC p ν ν₁)
    (x : D₁.X) (a : A) (hd : Dlog ν (p.xe x) a) : Dlog ν₁ x (f a) := by
  intro j hj
  have hb₁ := b_zero_of_letBC p hb h
  obtain ⟨hψ, H⟩ := h.2 x
  choose i hi using fun k => exists_chart D.P.isLB
    (Out.DegPre.gtφT D (epsR A) ν.b (p.xe x) k (cpt (DualNumber A)))
  have m : ⊤ ≤ (𝟙 (Sp (DualNumber A))) ⁻¹ᵁ LB.wchart D.P.L (Out.DegPre.gtφT D (epsR A) ν.b (p.xe x)) i :=
    (top_le_iff_cpt (𝟙 (Sp (DualNumber A))) _).2 (Set.mem_iInter.2 hi)
  have mk : ∀ k, Out.DegPre.gtφT D₁ (epsR A') ν₁.b x k (cpt (DualNumber A')) ∈
      (D.P.L.pull (prj p)).U (fun _ => i k) := fun k => mem_pull.2 (by
    have : (spMap (dualMap f) ≫ Out.DegPre.gtφT D (epsR A) ν.b (p.xe x) k) (cpt (DualNumber A')) ∈ D.P.L.U (i k) :=
      Set.mem_iInter.1 (m (x := spMap (dualMap f) (cpt (DualNumber A'))) trivial) k
    rw [← hψ k] at this
    exact this)
  have mz : (𝟙 (Sp (DualNumber A')) : _ ⟶ _) (cpt (DualNumber A')) ∈
      LB.wchart (D.P.L.pull (prj p)) (Out.DegPre.gtφT D₁ (epsR A') ν₁.b x) (fun k _ => i k) ⊓
        LB.wchart D₁.P.L (Out.DegPre.gtφT D₁ (epsR A') ν₁.b x) j := ⟨Set.mem_iInter.2 mk, hj trivial⟩
  have e := congrArg (gm (𝟙 (Sp (DualNumber A'))) (cpt (DualNumber A')) _) (H (fun k _ => i k, j))
  have e₁ := ((gm_res _ _ _ mz _).trans ((gm_res _ _ _ mz.1 _).trans
    (gm_pull _ _ _ _ (m (x := spMap (dualMap f) (cpt (DualNumber A'))) trivial) _))).symm.trans
    (e.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_linCombIso p.w _ _ _ _ _ _ mz) (gm_res _ _ _ mz _))))
  have e₂ := gm_spMap (dualMap f) (𝟙 _) _ m (cpt (DualNumber A')) ((ν.s (p.xe x)).s i)
  rw [Category.comp_id, ← Category.id_comp (spMap (dualMap f))] at e₂
  have e₃ := toStkA_valR (𝟙 (Sp (DualNumber A'))) (LB.wchart D₁.P.L (Out.DegPre.gtφT D₁ (epsR A') ν₁.b x) j)
    (cpt (DualNumber A')) hj ((ν₁.s x).s j)
  refine (dlog_of_constU ?_ (e₂.symm.trans ((congrArg Units.val e₁).trans ((Units.val_mul _ _).trans
    (congrArg _ e₃.symm)))) (f a)).1 ?_
  · refine Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _ ?_ _
    have mk' : Out.DegPre.gtφT D₁ (epsR A') ν₁.b x k (cpt (DualNumber A')) ∈
      (D.P.L.pull (prj p)).U (fun _ => i k) ⊓ D₁.P.L.U (j k) := ⟨mk k, Set.mem_iInter.1 (hj trivial) k⟩
    obtain ⟨x₀, h₀⟩ := gtφT_const (D := D₁) (T := epsR A') x k
    exact gm_mem_constU _ _ fst_inl (x := x₀) ((Category.id_comp _).trans (by rw [hb₁]; exact h₀))
      ((D.P.L.pull (prj p)).U (fun _ => i k) ⊓ D₁.P.L.U (j k)) mk' _
  · have := congrArg f (hd i m)
    rw [map_mul] at this
    simp only [dualMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, zero_add, add_zero]
    exact this
end GlobalTheory.TorusTangent
