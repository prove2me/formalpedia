-- Prove2me | solution 1 for GlobalTheory.Dict.VacJet.jet_projA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:37:56.007347+00:00
-- url     : https://prove2.me/submissions/dd2b788b-ec92-4961-9ef6-55ddd33971ef

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_66.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaValueBound
import Definitions.hex_5f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NsmulApplyMemOfMemTensorLat
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_d3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L2OneEqIntegralFundamentalDomainDivVolume
import Definitions.hex_59.hex_95.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProjAEqSumReps
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_5f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRowHighestHarmonicPolyDerivUnitaryAction
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_ff.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetTranslateProjectedVacuumLe
import Theorems.hex_b9.hex_d9.Thm_GlobalTheory_Dict_VacJet_polyDeriv_rename
import Theorems.hex_dd.hex_7b.Thm_GlobalTheory_Dict_VacJet_sum_norm_coeff_rename
import Theorems.hex_ac.hex_e7.Thm_GlobalTheory_Dict_VacJet_polyDeriv_smul_dir
import Theorems.hex_21.hex_37.Thm_GlobalTheory_Dict_VacJet_thA_heisG_sum
import Theorems.hex_43.hex_ab.Thm_GlobalTheory_Dict_VacJet_rowPt_apply
import Theorems.hex_4d.hex_19.Thm_GlobalTheory_Dict_VacJet_map_pv_smul
import Theorems.hex_56.hex_d6.Thm_GlobalTheory_Dict_VacJet_mem_tensorLat_iff
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_bb.hex_62.Thm_GlobalTheory_Dict_ColPoly_polyDeriv_comp_linear
import Theorems.hex_13.hex_87.Thm_GlobalTheory_Dict_ThetaPT_theta_on_torus
import Theorems.hex_24.hex_17.Thm_GlobalTheory_Dict_VacMean_vac_proj_mean
import Theorems.hex_5b.hex_45.Thm_GlobalTheory_Dict_exists_torus_of_selfD
import Theorems.hex_18.hex_62.Thm_GlobalTheory_Dict_fock_laws
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_2a.hex_db.Thm_GlobalTheory_Jet_polyDeriv_smul_dir
import Theorems.hex_e7.hex_5c.Thm_GlobalTheory_Jet_polyDeriv_smul_fun
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_68.hex_09.Thm_GlobalTheory_TensorLat_tensorEps_neg
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_75.hex_e7.Thm_GlobalTheory_normalised_theta_value_bound
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c6.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_contDiff_of_diff
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_58.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_I2_jof_Hf_self_re
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_smul_fun
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacJet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
namespace GlobalTheory.Dict.VacJet
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : 𝓞 E, (w : E) + cc (w : E) = 1 → ∀ L : Lt E r, SelfD X L → ∀ Λ ∈ Vset E n 1, ∀ v : TF n g, IsVac X bas (w : E) (tens (stdL E n) L) v → ∀ x ∈ X.dom, X.IsOrtho x → ∀ t : ℝ, 0 < t → (∀ τ, X.c τ = t) → ∀ (θ : (Fin g → ℂ) → ℂ) (κ : ℂ), IsTheta1 X bas idx (w : E) x L θ → MeanOne X bas idx x L θ → (∀ z : Fin n → Fin g → ℂ, ∏ b, θ (z b) = κ * thA X bas idx v x z) → ∀ lam : ℝ, 0 < lam → (∀ u ∈ L, u ≠ 0 → lam ^ 2 ≤ (hx X bas idx x (pv X idx x u) (pv X idx x u)).re) → ∀ (y : Matrix (Fin n) (Fin r) E) (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) (d : ℕ), P.IsHomogeneous d → ‖κ * thP X hr bas idx (heisG X bas y (projA X bas (w : E) (tens Λ L) v)) P x‖ * Real.sqrt ((((stdL E n).toAddSubgroup.relIndex Λ.toAddSubgroup) : ℝ) ^ r) ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * (Real.pi * Real.exp 1 * t * d) ^ ((d : ℝ) / 2) * Real.sqrt 2 * (1 + 4 * Real.sqrt (2 * g * n) * (2 * (fdeg E : ℝ) ^ ((3 : ℝ) / 2) * n ^ 2 * rdE E) / (Real.sqrt Real.pi * lam)) ^ (g * n) := by
  intro E _ _ _ r X g q0 hr bas idx n hs hn w hw L hL Λ hΛ v hv x hx hox t ht hc θ κ hθ hm hκ lam hlam hmin
    y P d hP
  by_cases hκ0 : κ = 0
  · rw [hκ0, zero_mul, norm_zero, zero_mul]
    have : 0 ≤ rdE E := Real.rpow_nonneg (abs_nonneg _) _
    positivity
  obtain ⟨T, ψ, e, hT⟩ := exists_torus_of_selfD E r X g bas idx hs w hw L hL x hx hox t ht hc
  obtain ⟨hsec, hU, -⟩ := ThetaPT.theta_on_torus E r X g bas idx w L x t T ψ e hs hx hw hT
  obtain ⟨-, hH, hTL, hact, heps, he⟩ := hT
  obtain ⟨hs1, hl2⟩ := hsec θ hθ
  replace hl2 := hl2 hm
  obtain ⟨R, hR, hR', hcard, hpos, hproj⟩ :=
    VacMean.vac_proj_mean E r X g q0 hr bas idx n hs hn w hw L hL Λ hΛ v hv
  obtain ⟨-, -, him, -, -, hinj, -⟩ := hx_laws E r X g bas idx n hs hn x hx
  have hψ := map_pv_smul idx x e _ he
  have hlat := mem_tensorLat_iff idx x T ψ hTL hψ hΛ
  set Φ : Matrix (Fin n) (Fin r) E →+ (Fin n → I2.Vsp T.dim) := rowPt idx x ψ with hΦ
  have hΦinj : Function.Injective fun y => -Φ y := fun a b h => by
    funext k
    exact hinj (ψ.injective (congrFun (neg_injective h) k))
  have hΦL (a : Matrix (Fin n) (Fin r) E) (k) : Φ a k ∈ T.L ↔ a k ∈ L := by
    rw [hTL]
    exact ⟨fun ⟨u, hu, h⟩ => hinj (ψ.injective h) ▸ hu, fun h => ⟨_, h, rfl⟩⟩
  have hΦe (a : Matrix (Fin n) (Fin r) E) : TensorLat.tensorEps w (-Φ a) = epsW X (w : E) a := by
    rw [TensorLat.tensorEps_neg, TensorLat.tensorEps, epsW, I2.HC, Complex.im_sum]
    simp only [hΦ, rowPt_apply, ← hact, hH, him]
    push_cast
    rfl
  set s : (Fin 1 → I2.Vsp T.dim) → ℂ := fun v => θ (ψ.symm (v 0)) with hsdef
  have hs0 : s ≠ 0 := fun h => by
    rw [h] at hl2
    simp [I2.PT.l2, I2.PT.ptN2] at hl2
  let ρ : Harm.Var X.Ψ q0 X.p0 (Fin n) → I2.Letter n T.dim :=
    fun l => (l.2.2, e (idx.symm (rowOf X hr (l.1, l.2.1))))
  have hρ : Function.Injective ρ := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((rowOf X hr).injective (idx.symm.injective (e.injective h2)))
    exact Prod.ext h3 (Prod.ext h4 h1)
  have hcR : (R.image fun y => -Φ y).card = R.card := Finset.card_image_of_injective _ hΦinj
  obtain ⟨-, -, key⟩ := normalised_theta_value_bound T w hw heps s hs1 hs0 Λ hΛ.1
    (fun a ha => (hΛ.2.1 a).1 ha) (fun a ha => (hΛ.2.1 a).2 ha) (R.image fun y => -Φ y)
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact neg_mem ((hlat _).2 ⟨b, hR b hb, rfl⟩))
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := (hlat _).1 ha
      have h1 (c) (k) : Φ b k - (-Φ c) k ∈ T.L ↔ (-b) k - c k ∈ L := by
        rw [← neg_mem_iff, show (-b) k - c k = (-b - c) k from rfl, ← hΦL, map_sub, map_neg]
        simp only [Pi.sub_apply, Pi.neg_apply]
        congr! 1
        abel
      obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := hR' (-b) (neg_mem hb)
      refine ⟨-Φ c, ⟨Finset.mem_image_of_mem _ hc1, fun k => (h1 c k).2 (hc2 k)⟩, ?_⟩
      rintro _ ⟨h2, h3⟩
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 h2
      rw [hc3 c' ⟨hc', fun k => (h1 c' k).1 (h3 k)⟩])
    ((Real.sqrt R.card : ℝ) : ℂ)
    (by rw [hcR, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)])
    lam hlam
    (fun a ha h0 => by
      obtain ⟨u, hu, rfl⟩ := (hTL a).1 ha
      have h1 := hmin u hu (by
        rintro rfl
        exact h0 (by rw [show pv X idx x 0 = 0 from congrArg (· ∘ idx) (per_zero X x), map_zero]))
      rw [← hH, I2.jof_Hf_self_re] at h1
      exact le_of_sq_le_sq h1 (norm_nonneg _))
    ({()} : Finset Unit) (fun _ => 1) (by simp) (fun _ => -Φ y) (MvPolynomial.rename ρ P) d
    hP.rename_isHomogeneous
  rw [Finset.sum_singleton, hl2, Real.sqrt_one, one_pow, div_one, _root_.one_mul, sum_norm_coeff_rename hρ,
    Finset.card_singleton, Nat.cast_one, _root_.one_mul, ← Fintype.card_congr e, Fintype.card_fin,
    Finset.sum_image fun a _ b _ h => hΦinj h] at key
  simp only [hΦe] at key
  set G := T.U 1 (-Φ y) (∑ a ∈ R, epsW X (w : E) a • T.U 1 (-Φ a) (I2.tens T fun _ => s)) with hG
  let A : (Fin n → Fin g → ℂ) ≃L[ℂ] (Fin n → I2.Vsp T.dim) :=
    ContinuousLinearEquiv.piCongrRight fun _ => ψ.toContinuousLinearEquiv
  obtain ⟨-, -, -, hdiff, hlast⟩ := fock_laws E r X g bas idx n hs hn x hx 1 θ
  have hGA (z : Fin n → Fin g → ℂ) : G (A z) = ∑ a ∈ R, epsW X (w : E) a *
      ∏ b, fock X bas idx x 1 (pv X idx x (y b)) (fock X bas idx x 1 (pv X idx x (a b)) θ) (z b) := by
    have h1 (a : Matrix (Fin n) (Fin r) E) : T.U 1 (-Φ a) (I2.tens T fun _ => s) =
        fun v => ∏ b, fock X bas idx x 1 (pv X idx x (a b)) θ (ψ.symm (v b)) := by
      funext v
      rw [hU n 1 (fun _ => θ) (fun b => pv X idx x (a b)) (fun b => ψ.symm (v b))]
      simp only [LinearEquiv.apply_symm_apply]
      rfl
    have h2 (a : Matrix (Fin n) (Fin r) E) :=
      hU n 1 (fun b => fock X bas idx x 1 (pv X idx x (a b)) θ) (fun b => pv X idx x (y b)) z
    simp only [h2, ← h1]
    simp only [hG, I2.PT.U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  have hGd : ContDiff ℂ (⊤ : ℕ∞) G := by
    have h1 : G = (fun z => G (A z)) ∘ A.symm := by
      funext v
      simp
    rw [h1, funext hGA]
    refine I2.contDiff_of_diff (Differentiable.comp ?_ A.symm.differentiable)
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul ?_ _
    refine (contDiff_prod fun b _ => (I2.contDiff_of_diff ((fock_laws E r X g bas idx n hs hn x hx 1 _).2.2.2.1
      (hdiff hθ.1 _) _)).comp (contDiff_apply ℂ (Fin g → ℂ) b)).differentiable (by simp)
  have hsb (a) : IsSB (heisG X bas a v) := ((heisG_laws E r X g bas idx n hs hn).2.2.2 a v hv.1).1
  have hth : thA X bas idx (heisG X bas y (projA X bas (w : E) (tens Λ L) v)) x =
      (κ⁻¹ * (R.card : ℂ)⁻¹) • fun z => G ((A : (Fin n → Fin g → ℂ) →L[ℂ] (Fin n → I2.Vsp T.dim)) z) := by
    funext z
    rw [hproj, thA_heisG_sum idx hs hn hx y R _ _ _ hsb, Pi.smul_apply, ContinuousLinearEquiv.coe_coe, hGA]
    have h2 (a : Matrix (Fin n) (Fin r) E) :=
      hlast (fun b => fock X bas idx x 1 (pv X idx x (a b)) θ) κ _ (hsb a) (hlast _ κ v hv.1 hκ a) y z
    simp only [h2, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  have hdir : (fun l => (A : (Fin n → Fin g → ℂ) →L[ℂ] (Fin n → I2.Vsp T.dim)) (letterDir X hr idx l)) =
      fun l => ((Real.sqrt t : ℝ) : ℂ) • I2.dir (ρ l) := by
    funext l b
    change ψ (letterDir X hr idx l b) = _
    by_cases h : b = l.2.2
    · subst h
      simp only [letterDir, I2.dir, ρ, Pi.smul_apply, Pi.single_eq_same, (he _).2]
    · simp [letterDir, I2.dir, ρ, h]
  rw [thP, hth, I2.polyDeriv_smul_fun _ _ (hGd.fun_comp (ContinuousLinearMap.contDiff _)),
    ColPoly.polyDeriv_comp_linear hGd, hdir, polyDeriv_smul_dir hP, ← polyDeriv_rename hGd, map_zero]
  have hc0 : (0 : ℝ) < R.card := by exact_mod_cast hpos
  have hsq : 0 < Real.sqrt R.card := Real.sqrt_pos.2 hc0
  have hpw : (Real.pi * Real.exp 1 * t * d) ^ ((d : ℝ) / 2) =
      Real.sqrt t ^ d * (Real.pi * Real.exp 1 * d) ^ ((d : ℝ) / 2) := by
    rw [mul_right_comm _ t, Real.mul_rpow (by positivity) ht.le, _root_.mul_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 2
    ring
  rw [← Nat.cast_pow, ← hcard, hpw]
  have hk : ‖κ‖ ≠ 0 := norm_ne_zero_iff.2 hκ0
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left key (pow_nonneg (Real.sqrt_nonneg t) d)).trans_eq (by ring))
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 := Real.mul_self_sqrt hc0.le
  set q := Real.sqrt R.card
  rw [← h3]
  field_simp
end GlobalTheory.Dict.VacJet
