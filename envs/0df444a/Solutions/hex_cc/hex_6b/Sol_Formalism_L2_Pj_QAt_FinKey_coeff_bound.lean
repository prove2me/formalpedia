-- Prove2me | solution 1 for Formalism.L2.Pj.QAt.FinKey.coeff_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:33:11.782156+00:00
-- url     : https://prove2.me/submissions/a1950117-0e21-40c3-a0cf-49f5e2263ce9

import Definitions.hex_78.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_FinKey
import Definitions.hex_f9.hex_e2.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_ExistsCoeffNormOne
import Theorems.hex_04.hex_0a.Thm_Formalism_L2_Pj_QAt_FinKey_frameLin_homog
import Theorems.hex_17.hex_d8.Thm_Formalism_L2_Pj_QAt_FinKey_exists_coeff_norm_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_09.hex_ee.Thm_Formalism_L2_Pj_QAt_FinKey_subA_sum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
namespace Formalism.L2.Pj.QAt
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FreeQuotientRank MvPolynomial
namespace FinKey
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
private theorem eval_map_detZ_lemma {K : Type} [CommRing K] (D : Datum H) (x : ArcLt D → K) :
    eval x (map (Int.castRingHom K) (detZ D)) =
      ∏ τ : E →+* ℂ, (Matrix.of fun i l : Fin (D.mult τ) => x ⟨τ, i, l⟩).det := by
  rw [detZ, map_prod, map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have h := RingHom.map_det ((eval x).comp (map (Int.castRingHom K)))
    (Matrix.of fun i l : Fin (D.mult τ) => (X (⟨τ, i, l⟩ : ArcLt D) : MvPolynomial (ArcLt D) ℤ))
  rw [RingHom.comp_apply] at h
  rw [h]
  congr 1
  ext i l
  simp
private theorem coeff_lcoeffPoly_lemma_2 {σ K₁ : Type} [Field K₁] (P : MvPolynomial σ (LaurentSeries K₁))
    (k : ℤ) (ν : σ →₀ ℕ) : coeff ν (lcoeffPoly P k) = (P.coeff ν).coeff k := by
  classical
  rw [lcoeffPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]
private theorem coeff_bind_scale_lemma_3 {σ K : Type} [NormedField K] (s : σ → K) (Q : MvPolynomial σ K)
    (ν : σ →₀ ℕ) :
    coeff ν (bind₁ (fun x => C (s x) * X x) Q) = (ν.prod fun x e => s x ^ e) * coeff ν Q := by
  classical
  induction Q using MvPolynomial.induction_on'
  next u a =>
    rw [MvPolynomial.bind₁_monomial]
    have hprod : (∏ i ∈ u.support, (C (s i) * X i) ^ u i : MvPolynomial σ K) =
        monomial u (∏ i ∈ u.support, s i ^ u i) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    rw [hprod, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h
      rw [Finsupp.prod, mul_comm]
    · rw [mul_zero]
  next p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
private theorem norm_subA_le_lemma_4 {K : Type} [NormedField K]
    (A : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K) (Cb : ℝ) (hC0 : 0 ≤ Cb)
    (hA : ∀ τ k l, ‖A τ k l‖ ≤ Cb) (y z : ArcLt Dw) : ‖subA A y z‖ ≤ Cb := by
  obtain ⟨σ, i, l⟩ := y
  obtain ⟨σ', i', l'⟩ := z
  simp only [subA]
  by_cases hσ : σ' = σ
  · subst hσ
    by_cases hi : i' = i
    · subst hi
      simpa using hA σ' l' l
    · simp [hi, hC0]
  · simp [hσ, hC0]
private theorem exists_lcoeffPoly_eq_zero_lemma_5 {σ K₁ : Type} [Field K₁]
    (P : MvPolynomial σ (LaurentSeries K₁)) :
    ∃ b : ℕ, ∀ k : ℤ, k < -(b : ℤ) → lcoeffPoly P k = 0 := by
  refine ⟨∑ μ' ∈ P.support, (-(P.coeff μ').order).toNat, fun k hk => ?_⟩
  rw [lcoeffPoly]
  refine Finset.sum_eq_zero fun μ' hμ' => ?_
  have hle : (-(P.coeff μ').order).toNat ≤ ∑ μ' ∈ P.support, (-(P.coeff μ').order).toNat :=
    Finset.single_le_sum (f := fun μ' => (-(P.coeff μ').order).toNat) (fun _ _ => Nat.zero_le _) hμ'
  have h1 := Int.self_le_toNat (-(P.coeff μ').order)
  have hc : (P.coeff μ').coeff k = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_order
    omega
  rw [hc, map_zero]
private theorem isHomogeneous_frame_lemma_6 {K₁ : Type} [Field K₁] {K : Type} [NormedField K] (ι : K₁ →+* K)
    (P : MvPolynomial (ArcLt Dw) (LaurentSeries K₁)) (d : ℕ) (hP : P.IsHomogeneous d)
    (Bm : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K)
    (lam : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → K) (c : K) (k : ℤ) :
    (C c * bind₁ (frameLin Bm lam) (map ι (lcoeffPoly P k))).IsHomogeneous d := by
  have hQh : (map ι (lcoeffPoly P k)).IsHomogeneous d := by
    intro ν hν
    apply hP
    intro h0
    apply hν
    rw [MvPolynomial.coeff_map, coeff_lcoeffPoly_lemma_2, h0]
    all_goals simp
  have hb : (bind₁ (frameLin Bm lam) (map ι (lcoeffPoly P k))).IsHomogeneous d := by
    have h := hQh.eval₂ C (frameLin Bm lam) (fun r => isHomogeneous_C (ArcLt Dw) r)
      (fun x => frameLin_homog Bm lam x)
    rw [one_mul] at h
    exact h
  have h := (isHomogeneous_C (ArcLt Dw) c).mul hb
  rw [zero_add] at h
  exact h
private theorem eval_frame_lemma_7 {K : Type} [NormedField K]
    (Bm : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K)
    (lam : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → K) (c : K) (Q : MvPolynomial (ArcLt Dw) K)
    (x : ArcLt Dw → K) :
    eval x (C c * bind₁ (frameLin Bm lam) Q) = c * eval (frameSub Bm lam x) Q := by
  have hfs : ∀ y, eval x (frameLin Bm lam y) = frameSub Bm lam x y := fun y => by
    simp only [frameLin, frameSub, map_sum, map_mul, eval_X, eval_C, Finset.sum_mul, mul_assoc]
  rw [map_mul, eval_C]
  congr 1
  induction Q using MvPolynomial.induction_on <;> simp_all
private theorem coeff_subst_lemma_8 {K : Type} [NormedField K]
    (A Bm : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K) (hAB : ∀ τ, A τ * Bm τ = 1)
    (lam : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → K) (c : K) (Q : MvPolynomial (ArcLt Dw) K)
    (μ : ArcLt Dw →₀ ℕ) :
    coeff μ (bind₁ (fun i => ∑ k : ArcLt Dw, C (subA A i k) * (X k : MvPolynomial (ArcLt Dw) K))
        (C c * bind₁ (frameLin Bm lam) Q)) =
      c * ((μ.prod fun x e => (lam x.1 x.2.2)⁻¹ ^ e) * coeff μ Q) := by
  have hfun : (fun y => bind₁ (fun i => ∑ k : ArcLt Dw, C (subA A i k) *
      (X k : MvPolynomial (ArcLt Dw) K)) (frameLin Bm lam y)) = fun x => C (lam x.1 x.2.2)⁻¹ * X x :=
    funext fun x => by
      obtain ⟨τ, i, j⟩ := x
      have key : ∀ k : Fin (Dw.mult τ), ∑ l, A τ k l * Bm τ l j = if k = j then 1 else 0 := by
        intro k
        have h := congrFun (congrFun (hAB τ) k) j
        rwa [Matrix.mul_apply, Matrix.one_apply] at h
      simp only [frameLin, map_sum, map_mul, bind₁_X_right, bind₁_C_right, subA_sum, Finset.sum_mul]
      calc _ = ∑ k : Fin (Dw.mult τ), C ((∑ l, A τ k l * Bm τ l j) * (lam τ j)⁻¹) *
              (X ⟨τ, i, k⟩ : MvPolynomial (ArcLt Dw) K) := by
            show ∑ l : Fin (Dw.mult τ), ∑ k : Fin (Dw.mult τ), C (A τ k l) *
              (X ⟨τ, i, k⟩ : MvPolynomial (ArcLt Dw) K) * (C (Bm τ l j) * C (lam τ j)⁻¹) = _
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.sum_mul, map_sum, map_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
        _ = C (lam τ j)⁻¹ * X ⟨τ, i, j⟩ := by
            rw [Finset.sum_eq_single j]
            · simp [key]
            · intro k _ hkj
              simp [key, hkj]
            · intro h
              exact absurd (Finset.mem_univ j) h
  rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_bind₁, hfun, MvPolynomial.coeff_C_mul,
    coeff_bind_scale_lemma_3]
end FinKey
end Formalism.L2.Pj.QAt
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FreeQuotientRank MvPolynomial
open Formalism.L2.Pj.QAt.FinKey
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
set_option maxHeartbeats 800000
namespace Formalism.L2.Pj.QAt.FinKey
theorem _root_.solution (hFC : FinCoreStatement) (hBC : BasisChangeStatement)
    {K₁ : Type} [Field K₁] {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (ι : K₁ →+* K) (K₀ : Subfield K) (hres : ReciprocityTheory.MultiplicativeHeights.ResidueFieldInfiniteOn (K₀ : Set K)) (S : Set K)
    (hS1 : ∀ t ∈ S, 0 < ‖t‖ ∧ ‖t‖ < 1)
    (hS2 : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε > (0 : ℝ), ∃ t ∈ S, |‖t‖ - ρ| < ε)
    (hS3 : ∀ t ∈ S, ∀ τ ∈ K₀, ‖τ‖ = 1 → t * τ ∈ S)
    (P : MvPolynomial (ArcLt Dw) (LaurentSeries K₁)) (d : ℕ) (hP : P.IsHomogeneous d) (n : ℕ)
    (γ : K) (hγ : γ ≠ 0) (lam : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → K) (hlam : ∀ τ k, lam τ k ≠ 0)
    (A Bm : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) K) (hAB : ∀ τ, A τ * Bm τ = 1)
    (Cb : ℝ) (hC : 1 ≤ Cb) (hA : ∀ τ k l, ‖A τ k l‖ ≤ Cb)
    (hbd : ∀ t ∈ S, ∀ Y : ArcLt Dw → K, (∀ x, Y x ∈ K₀ ∧ ‖Y x‖ ≤ 1) →
      ‖∏ τ : E →+* ℂ, (Matrix.of fun i l : Fin (Dw.mult τ) => Y ⟨τ, i, l⟩).det‖ = 1 →
      Filter.Tendsto (fun k : ℤ => ‖eval (frameSub Bm lam Y) (map ι (lcoeffPoly P k)) * t ^ k‖)
        Filter.cofinite (nhds 0) ∧
      ‖(γ ^ n)⁻¹ * ∑' k : ℤ, eval (frameSub Bm lam Y) (map ι (lcoeffPoly P k)) * t ^ k‖ ≤ 1)
    (μ : ArcLt Dw →₀ ℕ) (m : ℤ) :
    ‖ι ((P.coeff μ).coeff m)‖ ≤ ‖γ‖ ^ n * (μ.prod fun x e => ‖lam x.1 x.2.2‖ ^ e) * Cb ^ d := by
  classical
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ → MvPolynomial (ArcLt Dw) K,
      ∀ k, R k = C (γ ^ n)⁻¹ * bind₁ (frameLin Bm lam) (map ι (lcoeffPoly P k)) :=
    ⟨_, fun _ => rfl⟩
  have hC0 : (0 : ℝ) ≤ Cb := by linarith
  have hRh : ∀ k, (R k).IsHomogeneous d := fun k => by
    rw [hRdef]
    exact isHomogeneous_frame_lemma_6 ι P d hP Bm lam _ k
  have hevR : ∀ (k : ℤ) (x : ArcLt Dw → K),
      eval x (R k) = (γ ^ n)⁻¹ * eval (frameSub Bm lam x) (map ι (lcoeffPoly P k)) := fun k x => by
    rw [hRdef]
    exact eval_frame_lemma_7 Bm lam _ _ x
  have hδ1 : ∀ ν, ‖coeff ν (map (Int.castRingHom K) (detZ Dw))‖ ≤ 1 := fun ν => by
    rw [MvPolynomial.coeff_map]
    exact IsUltrametricDist.norm_intCast_le_one K _
  have hframe : ∀ t ∈ S, ∀ x : ArcLt Dw → K, (∀ i, x i ∈ K₀ ∧ ‖x i‖ ≤ 1) →
      ‖eval x (map (Int.castRingHom K) (detZ Dw))‖ = 1 →
      Filter.Tendsto (fun k => ‖eval x (R k) * t ^ k‖) Filter.cofinite (nhds 0) ∧
      ‖∑' k, eval x (R k) * t ^ k‖ ≤ 1 := by
    intro t ht x hx hdet
    rw [eval_map_detZ_lemma] at hdet
    obtain ⟨h1, h2⟩ := hbd t ht x hx hdet
    constructor
    · have h3 := h1.const_mul ‖(γ ^ n)⁻¹‖
      rw [mul_zero] at h3
      refine h3.congr fun k => ?_
      simp only [hevR, norm_mul, mul_assoc]
    · simp only [hevR, mul_assoc]
      rw [tsum_mul_left]
      exact h2
  obtain ⟨b, hbR'⟩ := exists_lcoeffPoly_eq_zero_lemma_5 P
  have hbR : ∀ k : ℤ, k < -(b : ℤ) → R k = 0 := fun k hk => by
    rw [hRdef, hbR' k hk, map_zero, map_zero, mul_zero]
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = μ.prod fun x e => ‖lam x.1 x.2.2‖ ^ e := ⟨_, rfl⟩
  have hG : ‖μ.prod fun x e => (lam x.1 x.2.2)⁻¹ ^ e‖ = L⁻¹ := by
    rw [hLdef]
    simp only [Finsupp.prod, norm_prod, norm_pow, norm_inv, inv_pow, Finset.prod_inv_distrib]
  have hL : 0 < L := by
    rw [hLdef, Finsupp.prod]
    exact Finset.prod_pos fun x _ => pow_pos (norm_pos_iff.mpr (hlam _ _)) _
  have hγn : 0 < ‖γ‖ ^ n := pow_pos (norm_pos_iff.mpr hγ) n
  obtain ⟨hcoef, -⟩ := hFC K K₀ hres S hS1 hS2 hS3 (ArcLt Dw) (map (Int.castRingHom K) (detZ Dw))
    hδ1 (exists_coeff_norm_one Dw) R b hbR hframe m
  have hB := hBC K (ArcLt Dw) (R m) d (hRh m) hcoef (subA A) Cb hC
    (fun y z => norm_subA_le_lemma_4 A Cb hC0 hA y z) μ
  rw [hRdef, coeff_subst_lemma_8 A Bm hAB lam, MvPolynomial.coeff_map, coeff_lcoeffPoly_lemma_2,
    norm_mul, norm_mul, norm_inv, norm_pow, hG] at hB
  rw [← hLdef]
  calc ‖ι ((P.coeff μ).coeff m)‖
      = L * (‖γ‖ ^ n * ((‖γ‖ ^ n)⁻¹ * (L⁻¹ * ‖ι ((P.coeff μ).coeff m)‖))) := by
        rw [mul_inv_cancel_left₀ hγn.ne', mul_inv_cancel_left₀ hL.ne']
    _ ≤ L * (‖γ‖ ^ n * Cb ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hγn.le) hL.le
    _ = ‖γ‖ ^ n * L * Cb ^ d := by ring
end Formalism.L2.Pj.QAt.FinKey
