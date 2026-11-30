-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:18:18.286268+00:00
-- url     : https://prove2.me/submissions/ae70812b-74e2-4fe2-8e87-8ac731c38ae2

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_10.hex_c9.Thm_PositivityTheory_Xgn_JetKernelRank_co_mul
import Theorems.hex_40.hex_a0.Thm_PositivityTheory_Xgn_JetKernelRank_co_map
import Theorems.hex_93.hex_3f.Thm_PositivityTheory_Xgn_JetKernelRank_map_lineCoeffConst
import Theorems.hex_5f.hex_90.Thm_PositivityTheory_Xgn_JetKernelRank_map_dir
import Theorems.hex_ef.hex_46.Thm_PositivityTheory_Xgn_JetKernelRank_linalg
import Theorems.hex_2e.hex_dc.Thm_PositivityTheory_Xgn_JetKernelRank_pair_nondeg
import Theorems.hex_a6.hex_be.Thm_PositivityTheory_Xgn_JetKernelRank_exists_tensor
import Theorems.hex_f8.hex_d7.Thm_PositivityTheory_Xgn_JetKernelRank_exists_ker
import Theorems.hex_f0.hex_1e.Thm_PositivityTheory_Xgn_JetKernelRank_pt_inj
import Theorems.hex_e4.hex_11.Thm_PositivityTheory_Xgn_JetKernelRank_pt_surj
import Theorems.hex_65.hex_cc.Thm_PositivityTheory_Xgn_JetKernelRank_flat_surj
import Theorems.hex_5f.hex_ae.Thm_PositivityTheory_Xgn_JetKernelRank_ker_dvd
import Theorems.hex_ae.hex_64.Thm_PositivityTheory_Xgn_JetKernelRank_second_jet_expansion
import Theorems.hex_ca.hex_3e.Thm_PositivityTheory_Xgn_JetKernelRank_cp_nat
import Theorems.hex_d7.hex_6d.Thm_PositivityTheory_Xgn_JetKernelRank_cp_zero
import Theorems.hex_4d.hex_c2.Thm_PositivityTheory_Xgn_JetKernelRank_cp_act
import Theorems.hex_6e.hex_e9.Thm_PositivityTheory_Xgn_JetKernelRank_cp_inj
import Theorems.hex_79.hex_53.Thm_PositivityTheory_Xgn_JetKernelRank_chi_chart
import Theorems.hex_c7.hex_e3.Thm_PositivityTheory_Xgn_JetKernelRank_Chi_unique
import Theorems.hex_b2.hex_ef.Thm_PositivityTheory_Xgn_JetKernelRank_Chi_nat
import Theorems.hex_7b.hex_67.Thm_PositivityTheory_Xgn_JetKernelRank_chi_exists
import Theorems.hex_3b.hex_04.Thm_PositivityTheory_Xgn_JetKernelRank_chi_one
import Theorems.hex_e7.hex_5e.Thm_PositivityTheory_Xgn_JetKernelRank_chi_mul
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_32.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_id
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ff.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Conj_rhoH_apply
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_SameVec_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_39.hex_35.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cube__6ab39bbe7291
import Theorems.hex_85.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_ev
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
import Theorems.hex_f7.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_cc_ev
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory.Xgn.JetKernelRank Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD ReciprocityTheory.ChartRestriction.G.DVR TensorProduct
  Algebra.TensorProduct TrivSqZeroExt
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (t : SAB H (Sp k)), IsProper t.G.hom → Out.KTriv t.G t.PP.L → ∀ (d : ℕ) (g : GermAt t (𝟙 (Sp k)) d) (a : 𝓞 E) (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] (i : Sp A ⟶ t.G.left), IsPullback i (spMap (algebraMap k A)) (t.act.act a).left (η[t.G]).left → p ^ Module.finrank k (LinearMap.ker (rhoH g.B a)) ∣ Module.finrank k A := by
  intro E _ _ _ H _ hs k _ _ p _ _ t hpr hK d g a A _ _ _ i hp
  have hA := AbelianSchemeGerms.isAbelianScheme_of_proper t.G t.semi
  have := t.act.hom a
  have := t.act.hom (H.bar a)
  obtain ⟨κ, h₁, h₂⟩ := exists_ker i hp
  obtain ⟨w, hw, hU⟩ := g.frame.ad a
  obtain ⟨U, hU₁, hU₂⟩ := hU 3
  have hW : AdSum (t.act.act a) (t.act.act (H.bar a))
      (Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)])
        (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G])) (Sum.elim (cε 2) (fun I => -cε 2 I)) :=
    fun {T} p q U _ h => by
      refine (prod_sum₂ (K := ULift.{0} (Finset (Fin 2))) (K' := ULift.{0} (Finset (Fin 2))) (U := U) _
        (prod_cube₂ _ _ fun r => h ((lift p q).left ≫ r))
        (prod_neg _ _ (prod_cube₂ _ _ fun r => h ((lift p q).left ≫ r)))).trans ?_
      simp only [← Over.comp_left, MonObj.comp_mul, MonObj.comp_one, lift_fst, lift_snd, lift_fst_assoc,
        lift_snd_assoc]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
  obtain ⟨r, s, u, v, lu, lv, hu, hv, huv, hle⟩ :=
    linalg (rho g.B a) (rho g.B (star a)) (bil (g.B.ad a) 1 1) _ (rhoH_apply g.B a)
  rw [hs] at hv
  refine (pow_dvd_pow p hle).trans ?_
  have cc : MvPowerSeries.constantCoeff (g.B.ad a) = 1 := by
    rw [← PositivityTheory.HtPt.Ca.cc_ev (a := ![0, Germ.pt k (n := 1) d 0]) (fun j i => by fin_cases j <;> simp [Germ.pt]),
      g.B.adjoint_zero_fst, map_one]
  have h11 : ∀ (R : Type) [CommRing R] [Algebra k R], Chi w (1 : Ov k R ⟶ t.G) 1 1 := fun R _ _ => by
    have h0 : ∀ i j : Fin d, (0 : Fin d → R) i * (0 : Fin d → R) j = 0 := by simp
    have := chi_chart g w a U hU₂ 0 0 h0 h0 (by simp) (by simp)
    obtain ⟨α, β, e⟩ := second_jet_expansion (k := k) 0 0 h0 h0 (g.B.ad a)
    rw [cp_zero g _ _ rfl, hU₁, e, cc] at this
    simpa using this
  have sq : ∀ {n : ℕ} (v : Fin n → Fin d → k) (i j : Fin d),
      (inr (fun l => v l i) : Sq k n) * inr (fun l => v l j) = 0 := fun v i j => inr_mul_inr _ _ _
  have kill : ∀ {n : ℕ} (v : Fin n → Fin d → k) (M : Matrix (Fin d) (Fin d) k), (∀ l, M.mulVec (v l) = 0) →
      ∀ j, ∑ i, M j i • (inr (fun l => v l i) : Sq k n) = 0 := fun v M h j => by
    refine TrivSqZeroExt.ext (by simp [fst_sum]) (funext fun l => ?_)
    simpa [snd_sum, Matrix.mulVec, dotProduct] using congrFun (h l) j
  have dirv : ∀ {n : ℕ} (v : Fin n → Fin d → k), LinearIndependent k v → ∀ l : Fin n → k,
      hm (dir l) ≫ cp g _ (sq v) = 1 → ∀ i, l i = 0 := fun v lv l h => by
    rw [cp_nat g _ _ _ (fun j => (inr ((∑ i, l i • v i) j) : DualNumber k)) (fun _ _ => inr_mul_inr _ _ _)
      (fun j => by simp [dir, dotProduct])] at h
    exact Fintype.linearIndependent_iff.1 lv l (cp_inj g hs _ _ h)
  let z : Ov k (Sq k r) ⟶ t.G := cp g _ (sq v)
  have hz : z ≫ t.act.act (H.bar a) = 1 := cp_act g _ _ _ (kill v _ hv)
  have ker : ∀ {T : Over (Sp k)} (y : T ⟶ Ov k A), (y ≫ κ) ≫ t.act.act a = 1 := fun y => by
    rw [Category.assoc, h₁, MonObj.comp_one]
  have ker' : ∀ {T : Over (Sp k)} (y : T ⟶ Ov k (Sq k r)), (y ≫ z) ≫ t.act.act (H.bar a) = 1 := fun y => by
    rw [Category.assoc, hz, MonObj.comp_one]
  obtain ⟨ψ, hψ⟩ := pt_surj h₂ (cp g _ (sq u)) (cp_act g _ _ _ (kill u _ hu))
  obtain ⟨e, he⟩ := pt_surj h₂ (1 : Ov k k ⟶ t.G) (MonObj.one_comp _)
  obtain ⟨Δ, hΔ⟩ := pt_surj h₂ ((hm (includeLeft : A →ₐ[k] A ⊗[k] A) ≫ κ) * (hm includeRight ≫ κ))
    (by rw [MonObj.mul_comp, ker, ker, _root_.mul_one])
  obtain ⟨c, hc⟩ := chi_exists hw hW (hm (includeLeft : A →ₐ[k] A ⊗[k] Sq k r) ≫ κ) (hm includeRight ≫ z)
    (ker _) (ker' _)
  have N : ∀ {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (θ : A →ₐ[k] B) (ν : Sq k r →ₐ[k] C),
      Chi w (hm includeLeft ≫ hm θ ≫ κ) (hm includeRight ≫ hm ν ≫ z) (Algebra.TensorProduct.map θ ν c) :=
    fun θ ν => by
      have := hc.nat (Algebra.TensorProduct.map θ ν)
      rwa [← Category.assoc, ← Category.assoc, homAt_comp, homAt_comp, map_comp_includeLeft, map_comp_includeRight,
        ← homAt_comp, ← homAt_comp, Category.assoc, Category.assoc] at this
  have c1 : c0 k r A c = 1 := by
    have := hc.nat (c0 k r A)
    rw [← Category.assoc (hm (c0 k r A)) (hm includeRight), homAt_comp,
      cp_nat g _ _ _ 0 (by simp) (fun j => by simp), cp_zero g _ _ rfl] at this
    exact this.unique (chi_one hA hw hW (h11 A) _).1
  have fψ : ∀ x, (ψ x).fst = e x := by
    have : (fstHom k k _).comp ψ = e := pt_inj h₁ h₂ (by
      rw [← homAt_comp, Category.assoc, hψ, he, cp_nat g _ _ _ 0 (by simp) (fun j => by simp), cp_zero g _ _ rfl])
    exact fun x => DFunLike.congr_fun this x
  have f0 : ∀ i, e (co i c) = 0 := fun i => by
    have := N e (AlgHom.id k _)
    rw [he, MonObj.comp_one] at this
    rw [← co_map, this.unique (chi_one hA hw hW (h11 _) _).2, Algebra.TensorProduct.one_def]
    simp
  refine ker_dvd h₁ h₂ p Δ hΔ e he (fun i => co i c) (fun i => ?_) f0 (Fintype.linearIndependent_iff.2 fun l hl => ?_)
    (fun j => LinearMap.proj j ∘ₗ sndHom k _ ∘ₗ ψ.toLinearMap) (fun j x y => ?_)
    (Fintype.linearIndependent_iff.2 fun l hl => ?_) (fun j i => ?_)
  · have a₁ := N Δ (AlgHom.id k _)
    rw [hΔ, MonObj.comp_mul] at a₁
    have a₂ := chi_mul hA hw hW (h11 _) (by rw [← Category.assoc]; exact ker _)
      (by rw [← Category.assoc]; exact ker' _) (N (includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k _))
      (N (includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k _))
    rw [← co_map, a₁.unique a₂, co_mul, co_map, co_map, map_lineCoeffConst, map_lineCoeffConst, c1]
    simp [add_comm]
  · obtain ⟨_, _, _⟩ := flat_surj h₂ hA
    have a₁ := N (AlgHom.id k A) (dir l)
    rw [map_dir, hl, c1, zero_tmul, add_zero, ← Algebra.TensorProduct.one_def, homAt_id, Category.id_comp] at a₁
    refine dirv v lv l (pair_nondeg hA t.PP.isLB hw hW hK _ (hm (dir l) ≫ z) (ker' _) fun T ρ x hx y J hJ => ?_)
    obtain ⟨x, rfl, -⟩ := h₂ T x hx
    obtain ⟨τ, rfl, rfl⟩ := exists_tensor x ρ
    have a₂ := (a₁ T τ y J hJ).trans ((chi_one hA hw hW (h11 _)
      (hm (includeRight : DualNumber k →ₐ[k] A ⊗[k] DualNumber k) ≫ hm (dir l) ≫ z)).2 T τ y J hJ).symm
    rw [MonObj.comp_one] at a₂
    simpa only [Category.assoc] using Units.ext a₂
  · simp [snd_mul, fψ, mul_comm]
  · refine dirv u lu l ?_
    have : (dir l).comp ψ = (Algebra.ofId k _).comp e := AlgHom.ext fun x => by
      have := DFunLike.congr_fun hl x
      ext
      · simp [dir, fψ, algebraMap_eq_inl]
      · simpa [dir, dotProduct, algebraMap_eq_inl] using this
    rw [← hψ, ← Category.assoc, homAt_comp, this, ← homAt_comp, Category.assoc, he, MonObj.comp_one]
  · have a₁ := N ψ (AlgHom.id k _)
    let a' : Fin d → Sq k s ⊗[k] Sq k r := fun m => inr (fun l => u l m) ⊗ₜ 1
    let b' : Fin d → Sq k s ⊗[k] Sq k r := fun m => 1 ⊗ₜ inr (fun l => v l m)
    have ha : ∀ i j, a' i * a' j = 0 := fun i j => by simp [a']
    have hb : ∀ i j, b' i * b' j = 0 := fun i j => by simp [b']
    rw [hψ, homAt_id, Category.id_comp, cp_nat g _ _ _ a' ha (fun _ => rfl), cp_nat g _ _ _ b' hb (fun _ => rfl)] at a₁
    have a₂ := chi_chart g w a U hU₂ a' b' ha hb
      (fun m => by simpa [a', sum_tmul, smul_tmul'] using congrArg (· ⊗ₜ[k] (1 : Sq k r)) (kill u _ hu m))
      (fun m => by simpa [b', tmul_sum] using congrArg ((1 : Sq k s) ⊗ₜ[k] ·) (kill v _ hv m))
    obtain ⟨α, β, e'⟩ := second_jet_expansion (k := k) a' b' ha hb (g.B.ad a)
    have a₃ := congrArg (fun q => (co i q).snd j) ((a₁.unique a₂).trans ((congrArg _ hU₁).trans e'))
    simp only [co_map] at a₃
    refine a₃.trans (Eq.trans ?_ (huv i j))
    simp [a', b', snd_sum, Algebra.TensorProduct.algebraMap_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end PositivityTheory.Xgn.JetKernelRank
