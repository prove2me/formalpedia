-- Prove2me | solution 1 for GlobalTheory.GenRatio.const_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:31.319652+00:00
-- url     : https://prove2.me/submissions/f2647eae-5f35-4274-8e66-cb9220f62d33

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}
namespace GlobalTheory.GenRatio
theorem _root_.solution {g : ℕ} {D₀ : Out.DegPre ℂ} {e : (Fin g → ℂ) → (Sp ℂ ⟶ D₀.P.A.left)} (he : IsHolTo Set.univ e)
    {th : D₀.P.L.Sec} {θ : (Fin g → ℂ) → ℂ} {κ κ' : ℂ} (h : IsFnInRigFrame D₀ e th (fun z => κ * θ z))
    (h' : IsFnInRigFrame D₀ e th (fun z => κ' * θ z)) (z₀ : Fin g → ℂ) (j : D₀.P.L.ι)
    (hne : valAt' (e z₀) (D₀.P.L.U j) (th.f j) ≠ 0) : κ = κ' := by
  obtain ⟨fr, d, n, t, r, v⟩ := h
  obtain ⟨fr', d', n', t', r', v'⟩ := h'
  have ex : ∀ z, ∃ i, ⊤ ≤ e z ⁻¹ᵁ D₀.P.L.U i := fun z => by
    obtain ⟨i, hi⟩ := exists_chart D₀.P.isLB (e z (IsLocalRing.closedPoint ℂ))
    exact ⟨i, fun q _ => (Subsingleton.elim (α := PrimeSpectrum ℂ) (IsLocalRing.closedPoint ℂ) q) ▸ hi⟩
  choose J hJ using ex
  have op : ∀ i, IsOpen {z | ⊤ ≤ e z ⁻¹ᵁ D₀.P.L.U i} := fun i => by simpa using (he _ (th.f i)).1
  let ρ : (Fin g → ℂ) → ℂ := fun z => fr (J z) z / fr' (J z) z
  have hρ : ∀ i z, ⊤ ≤ e z ⁻¹ᵁ D₀.P.L.U i → ρ z = fr i z / fr' i z := fun i z hi => by
    have hm : ⊤ ≤ e z ⁻¹ᵁ (D₀.P.L.U (J z) ⊓ D₀.P.L.U i) := fun q hq => ⟨hJ z hq, hi hq⟩
    have a := t _ _ z hm
    have a' := t' _ _ z hm
    have hg := left_ne_zero_of_mul (a ▸ n _ z (hJ z))
    show fr (J z) z / fr' (J z) z = _
    rw [a, a', mul_div_mul_left _ _ hg]
  have dρ : Differentiable ℂ ρ := fun z => by
    have hn := (op (J z)).mem_nhds (hJ z)
    refine (((d _).differentiableAt hn).mul
      (((d' _).differentiableAt hn).inv (n' _ z (hJ z)))).congr_of_eventuallyEq ?_
    filter_upwards [hn] with u hu using (hρ _ u hu).trans (div_eq_mul_inv _ _)
  have hU : ⊤ ≤ e z₀ ⁻¹ᵁ D₀.P.L.U j := by
    by_contra h
    exact hne (dif_neg h)
  have hn := (op j).mem_nhds hU
  have cv : ContinuousAt (fun z => valAt' (e z) (D₀.P.L.U j) (th.f j)) z₀ :=
    ((he _ (th.f j)).2.differentiableAt (by simpa using hn)).continuousAt
  have ev : ∀ᶠ z in nhds z₀, κ * ρ z = κ' := by
    filter_upwards [hn, cv.eventually_ne hne] with u hu hv
    have a : _ = κ * θ u * _ := v j u hu
    have a' : _ = κ' * θ u * _ := v' j u hu
    have hθ : θ u ≠ 0 := fun h0 => hv (by rw [a, h0]; ring)
    rw [hρ j u hu, ← mul_div_assoc, div_eq_iff (n' j u hu)]
    apply mul_left_cancel₀ hθ
    linear_combination a' - a
  have dl : Differentiable ℂ (fun s : ℂ => s • z₀) := differentiable_id.smul_const z₀
  have an : AnalyticOnNhd ℂ (fun s : ℂ => κ * ρ (s • z₀)) Set.univ := fun s _ =>
    (((dρ.comp dl).const_mul κ).analyticAt s)
  have ev' : (fun s : ℂ => κ * ρ (s • z₀)) =ᶠ[nhds 1] fun _ => κ' := by
    have : Filter.Tendsto (fun s : ℂ => s • z₀) (nhds 1) (nhds z₀) := by
      simpa using dl.continuous.tendsto 1
    exact this.eventually ev
  have := congrFun (an.eq_of_eventuallyEq analyticOnNhd_const ev') 0
  have r1 : ρ 0 = 1 := by
    show fr (J 0) 0 / fr' (J 0) 0 = 1
    rw [r _ (hJ 0), ← r' _ (hJ 0), div_self (n' _ 0 (hJ 0))]
  simpa [r1] using this
end GlobalTheory.GenRatio
