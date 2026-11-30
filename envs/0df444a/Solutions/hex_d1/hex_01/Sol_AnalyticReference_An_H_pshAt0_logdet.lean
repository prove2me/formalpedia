-- Prove2me | solution 1 for AnalyticReference.An.H.pshAt0_logdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:40:59.158472+00:00
-- url     : https://prove2.me/submissions/9918857c-d738-40d4-86ec-fb731acbfb87

import Definitions.hex_4e.hex_da.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogdet
import Definitions.hex_a0.hex_f0.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtDet
import Definitions.hex_4d.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivializationStatement
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Theorems.hex_5d.hex_2e.Thm_AnalyticReference_An_H_analyticAt_inv
import Theorems.hex_61.hex_e5.Thm_AnalyticReference_An_H_congr
import Theorems.hex_fb.hex_d3.Thm_AnalyticReference_An_H_contDiffAt_logdet
import Theorems.hex_14.hex_51.Thm_AnalyticReference_An_H_posDef_ofReal
import Theorems.hex_b8.hex_bc.Thm_AnalyticReference_An_H_psh_core
import Theorems.hex_6e.hex_70.Thm_AnalyticReference_An_H_sum
import Theorems.hex_a1.hex_d5.Thm_AnalyticReference_An_det_re_pos
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1f.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_uncentre_mem_ball
import Theorems.hex_d2.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_uncentre_self
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_03.hex_00.Thm_GlobalTheory_IsSymplecticBasis_left_right
import Theorems.hex_5c.hex_f8.Thm_GlobalTheory_IsSymplecticBasis_right_right
import Theorems.hex_0b.hex_76.Thm_GlobalTheory_IsSymplecticFamily_left_right
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn
import Theorems.hex_03.hex_4a.Thm_GlobalTheory_exists_isSymplecticBasis_of_finrank
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0e.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogCoverDescent_analyticAt_eval_27b94d595884
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace AnalyticReference.An.H
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology Matrix GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
variable {n : ℕ}
private theorem det_ne_zero_posDef_and_eq_of_herm_normalization {k : ℕ} {Q P H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian)
    (hpos : ∀ z : Fin k → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ H *ᵥ star z).re)
    (hS : ∀ i j, ((Q * H * Qᴴ) i j).im = 0)
    (hM : ∀ i j, ((P * H * Qᴴ) i j).im = if i = j then 1 else 0) :
    Q.det ≠ 0 ∧ ((P * Q⁻¹).map Complex.im).PosDef ∧
      H = Q⁻¹ * (((P * Q⁻¹).map Complex.im).map Complex.ofReal)⁻¹ * (Q⁻¹)ᴴ := by
  classical
  set Sc := Q * H * Qᴴ with hSc
  set S : Matrix (Fin k) (Fin k) ℝ := Sc.map Complex.re with hSdef
  have hScS : Sc = S.map Complex.ofReal := by
    ext i j
    apply Complex.ext <;> simp [S, hS]
  have hSh : Sc.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose Q hH
  have hSsymm : S.IsHermitian := by
    ext i j
    have := congrArg Complex.re (congrFun (congrFun hSh i) j)
    simpa [S, Matrix.conjTranspose_apply] using this
  have hSpos : ∀ x : Fin k → ℝ, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x := by
    intro x hx
    set xc : Fin k → ℂ := fun l => (x l : ℂ) with hxc
    have hstar : star xc = xc := by
      ext l
      simp [xc]
    have h1 : (xc ᵥ* Q) ⬝ᵥ H *ᵥ star (xc ᵥ* Q) = ((x ⬝ᵥ S *ᵥ x : ℝ) : ℂ) := by
      rw [Matrix.star_vecMul, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← hSc, hScS, hstar]
      simp [dotProduct, Matrix.mulVec, xc, Complex.ofReal_sum, Complex.ofReal_mul]
    have h2 : xc ᵥ* Q ≠ 0 := by
      intro h0
      apply hx
      ext i
      have hq : Qᴴ *ᵥ xc = 0 := by
        have := congrArg star h0
        rw [Matrix.star_vecMul, hstar] at this
        simpa using this
      have h3 : ((P * H * Qᴴ) *ᵥ xc) i = 0 := by
        rw [← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]
        rfl
      have him := congrArg Complex.im h3
      simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im, xc, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, add_zero, hM] at him
      simpa using him
    have h3 := hpos _ h2
    rw [h1, Complex.ofReal_re] at h3
    exact h3
  have hSpd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSsymm fun x hx => ?_
    simpa using hSpos x hx
  have hdetS : S.det ≠ 0 := (hSpd.det_pos).ne'
  have hdetQ : Q.det ≠ 0 := by
    intro h0
    apply hdetS
    have e1 : Sc.det = 0 := by
      rw [hSc, Matrix.det_mul, Matrix.det_mul, h0]
      simp
    have e2 : Sc.det = ((S.det : ℝ) : ℂ) := by
      rw [hScS]
      exact (RingHom.map_det Complex.ofRealHom S).symm
    rw [e2] at e1
    exact_mod_cast e1
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdetQ
  set τ := P * Q⁻¹ with hτ
  have hP : P = τ * Q := by
    rw [hτ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.mul_one]
  have hYS : τ.map Complex.im * S = 1 := by
    ext i j
    have h := hM i j
    rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Q, ← hSc, hScS] at h
    rw [Matrix.one_apply, ← h]
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im]
  have hY : τ.map Complex.im = S⁻¹ := (Matrix.inv_eq_left_inv hYS).symm
  have hYpd : (τ.map Complex.im).PosDef := by
    rw [hY]
    exact hSpd.inv
  refine ⟨hdetQ, hYpd, ?_⟩
  have hX : ((τ.map Complex.im).map Complex.ofReal)⁻¹ = Sc := by
    rw [hScS]
    apply Matrix.inv_eq_right_inv
    ext i j
    have := congrFun (congrFun hYS i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  rw [hX, hSc]
  rw [show Q⁻¹ * (Q * H * Qᴴ) * Q⁻¹ᴴ = (Q⁻¹ * Q) * H * (Q⁻¹ * Q)ᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  rw [Matrix.nonsing_inv_mul _ hQu]
  simp
private theorem contDiffAt_two_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {A : E → Matrix (Fin k) (Fin k) ℂ} {t : E} (h : ∀ p q, ContDiffAt ℝ 2 (fun u => A u p q) t) :
    ContDiffAt ℝ 2 (fun u => (A u).det) t := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  exact contDiffAt_prod (f := fun i u => A u (σ i) i) fun i _ => h (σ i) i
private theorem contDiffAt_two_inv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {A : E → Matrix (Fin k) (Fin k) ℂ} {t : E} (h : ∀ p q, ContDiffAt ℝ 2 (fun u => A u p q) t)
    (hd : (A t).det ≠ 0) (p q : Fin k) : ContDiffAt ℝ 2 (fun u => (A u)⁻¹ p q) t := by
  classical
  have e : ∀ u, (A u)⁻¹ p q = ((A u).det)⁻¹ * ((A u).updateRow q (Pi.single p 1)).det := by
    intro u
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [e]
  refine ((contDiffAt_two_det h).inv hd).mul (contDiffAt_two_det fun i j => ?_)
  by_cases hi : i = q
  · subst hi
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hi]
    exact h i j
private theorem contDiffAt_two_mul_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b d : ℕ}
    {A : E → Matrix (Fin a) (Fin b) ℂ} {B : E → Matrix (Fin b) (Fin d) ℂ} {t : E}
    (hA : ∀ p q, ContDiffAt ℝ 2 (fun u => A u p q) t) (hB : ∀ p q, ContDiffAt ℝ 2 (fun u => B u p q) t)
    (p : Fin a) (q : Fin d) : ContDiffAt ℝ 2 (fun u => (A u * B u) p q) t := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun l _ => (hA p l).mul (hB l q)
end AnalyticReference.An.H
end
end

set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology Matrix GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
variable {n : ℕ}
namespace AnalyticReference.An.H
theorem _root_.solution {k r : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n 0 k Λ)
    (U : Fin r → (Fin n → ℂ) → Fin k → ℂ) (π : Equiv.Perm (Fin n)) (ρ : ℝ) (hρ : 0 < ρ)
    (hU : ∀ j, DifferentiableOn ℂ (U j) (Metric.ball 0 1)) (hli : LinearIndependent ℂ fun j => U j 0) :
    PshAt0 fun t => Real.log (HodgeMetric.periodGram L U (HodgeMetric.uncentre 0 ρ π t)).det.re := by
  classical
  haveI := L.free
  haveI := L.fin
  obtain ⟨b, hb⟩ := GlobalTheory.exists_isSymplecticBasis_of_finrank (R := ℤ) (B := L.E) (fun x => L.alt x) L.unimod L.rank
  have hcA : AnalyticAt ℂ (HodgeMetric.uncentre (0 : Fin n → ℂ) ρ π) 0 := by
    have e : HodgeMetric.uncentre (0 : Fin n → ℂ) ρ π =
        fun t i => ((ρ : ℂ))⁻¹ * (t (π.symm i) - (0 : Fin n → ℂ) (π.symm i)) := rfl
    rw [e]
    exact analyticAt_pi_iff.mpr fun i =>
      analyticAt_const.mul ((LogCoverDescent.analyticAt_eval _ _).sub analyticAt_const)
  have hc0 : HodgeMetric.uncentre (0 : Fin n → ℂ) ρ π 0 = 0 := HodgeMetric.uncentre_self 0 ρ π
  set c := HodgeMetric.uncentre (0 : Fin n → ℂ) ρ π with hc
  let Q : (Fin n → ℂ) → Matrix (Fin k) (Fin k) ℂ := fun u => Matrix.of fun i a => L.P u (b (Sum.inr i)) a
  let P : (Fin n → ℂ) → Matrix (Fin k) (Fin k) ℂ := fun u => Matrix.of fun i a => L.P u (b (Sum.inl i)) a
  let W : (Fin n → ℂ) → Matrix (Fin r) (Fin k) ℂ := fun u => Matrix.of fun j a => U j u a
  have hcov : ∀ u ∈ Metric.ball (0 : Fin n → ℂ) 1, u ∈ logCover L.a_le := by
    intro u hu
    refine ⟨fun i => i.elim0, fun m _ => ?_⟩
    have := norm_le_pi_norm u m
    rw [Metric.mem_ball, dist_zero_right] at hu
    linarith
  have hexp : ∀ u : Fin n → ℂ, expCover 0 u = u := by
    intro u
    funext m
    simp [expCover]
  have hent : ∀ (A B H : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k),
      (A * H * Bᴴ) i j = (fun a => A i a) ⬝ᵥ H *ᵥ star (fun a => B j a) := by
    intro A B H i j
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
      Finset.sum_mul, Pi.star_apply, mul_assoc]
    exact Finset.sum_comm
  have key : ∀ u ∈ Metric.ball (0 : Fin n → ℂ) 1, (Q u).det ≠ 0 ∧
      ((P u * (Q u)⁻¹).map Complex.im).PosDef ∧
      L.H u = (Q u)⁻¹ * (((P u * (Q u)⁻¹).map Complex.im).map Complex.ofReal)⁻¹ * ((Q u)⁻¹)ᴴ := by
    intro u hu
    have hlc := hcov u hu
    have him : ∀ x y : Λ, (L.P u x ⬝ᵥ L.H u *ᵥ star (L.P u y)).im = (L.E x y : ℝ) := by
      intro x y
      have := L.im u hlc x y
      rwa [hexp] at this
    refine det_ne_zero_posDef_and_eq_of_herm_normalization ?_ ?_ ?_ ?_
    · have := L.herm u hlc
      rwa [hexp] at this
    · intro z hz
      have := L.pos u hlc z hz
      rwa [hexp] at this
    · intro i j
      rw [hent]
      simp only [Q, Matrix.of_apply]
      rw [him, hb.right_right]
      simp
    · intro i j
      rw [hent]
      simp only [Q, P, Matrix.of_apply]
      rw [him, hb.left_right]
      split_ifs <;> simp
  have hb0 : (0 : Fin n → ℂ) ∈ Metric.ball (0 : Fin n → ℂ) 1 := Metric.mem_ball_self one_pos
  have hball : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), c t ∈ Metric.ball (0 : Fin n → ℂ) 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hρ] with t ht
    exact HodgeMetric.uncentre_mem_ball hρ π (by simpa [dist_eq_norm] using ht)
  have hnb : Metric.ball (0 : Fin n → ℂ) 1 ∈ 𝓝 (c 0) := by
    rw [hc0]
    exact Metric.ball_mem_nhds _ one_pos
  have hPA : ∀ (x : Λ) (a : Fin k), AnalyticAt ℂ (fun t => L.P (c t) x a) 0 := by
    intro x a
    have h1 : AnalyticAt ℂ (fun w => L.P w x) (c 0) :=
      GlobalTheory.SCV.analyticAt_of_differentiableOn (L.hol x) (Filter.mem_of_superset hnb hcov)
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) a).analyticAt _).comp
      (h1.comp hcA)
  have hUA : ∀ (j : Fin r) (a : Fin k), AnalyticAt ℂ (fun t => U j (c t) a) 0 := by
    intro j a
    have h1 : AnalyticAt ℂ (U j) (c 0) := GlobalTheory.SCV.analyticAt_of_differentiableOn (hU j) hnb
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) a).analyticAt _).comp
      (h1.comp hcA)
  have hQA : ∀ p q, AnalyticAt ℂ (fun t => Q (c t) p q) 0 := fun p q => hPA _ q
  have hdQ0 : (Q (c 0)).det ≠ 0 := by
    rw [hc0]
    exact (key 0 hb0).1
  have hQiA := AnalyticReference.An.H.analyticAt_inv (A := fun t => Q (c t)) hQA hdQ0
  let τ : (Fin n → ℂ) → Matrix (Fin k) (Fin k) ℂ := fun t => P (c t) * (Q (c t))⁻¹
  let V : (Fin n → ℂ) → Matrix (Fin r) (Fin k) ℂ := fun t => W (c t) * (Q (c t))⁻¹
  have hτA : ∀ p q, AnalyticAt ℂ (fun t => τ t p q) 0 := by
    intro p q
    simp only [τ, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (hPA (b (Sum.inl p)) l).mul (hQiA l q)
  have hVA : ∀ p q, AnalyticAt ℂ (fun t => V t p q) 0 := by
    intro p q
    simp only [V, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (hUA p l).mul (hQiA l q)
  have hQ0u : IsUnit (Q (c 0)).det := isUnit_iff_ne_zero.mpr hdQ0
  have hinj : Function.Injective fun v : Fin r → ℂ => v ᵥ* V 0 := by
    intro v w hvw
    simp only [V] at hvw
    have h2 := congrArg (fun z => z ᵥ* Q (c 0)) hvw
    simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ0u, Matrix.mul_one] at h2
    rw [hc0] at h2
    have hl := Fintype.linearIndependent_iff.mp hli (v - w) (by
      ext a
      have := congrFun h2 a
      simp only [Matrix.vecMul, dotProduct, W, Matrix.of_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply]
      rw [sub_eq_zero]
      exact this)
    funext j
    have := hl j
    simpa [sub_eq_zero] using this
  have hImτ : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ((τ t).map Complex.im).PosDef :=
    hball.mono fun t ht => (key _ ht).2.1
  have hgram : ∀ u ∈ Metric.ball (0 : Fin n → ℂ) 1, (HodgeMetric.periodGram L U u)ᵀ =
      (Real.pi : ℂ) • ((W u * (Q u)⁻¹) * (((P u * (Q u)⁻¹).map Complex.im).map Complex.ofReal)⁻¹ *
        (W u * (Q u)⁻¹)ᴴ) := by
    intro u hu
    have hH := (key u hu).2.2
    have e : (HodgeMetric.periodGram L U u)ᵀ = (Real.pi : ℂ) • (W u * L.H u * (W u)ᴴ) := by
      ext i j
      simp only [Matrix.transpose_apply, HodgeMetric.periodGram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, W, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul, Pi.star_apply, mul_assoc]
      exact Finset.sum_comm
    rw [e, hH]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hgram' : ∀ t, c t ∈ Metric.ball (0 : Fin n → ℂ) 1 → (HodgeMetric.periodGram L U (c t))ᵀ =
      (Real.pi : ℂ) • (V t * (((τ t).map Complex.im).map Complex.ofReal)⁻¹ * (V t)ᴴ) :=
    fun t ht => hgram _ ht
  have hτS : ∀ p q, ContDiffAt ℝ 2 (fun t => τ t p q) 0 := fun p q =>
    ((hτA p q).contDiffAt).restrict_scalars ℝ
  have hVS : ∀ p q, ContDiffAt ℝ 2 (fun t => V t p q) 0 := fun p q =>
    ((hVA p q).contDiffAt).restrict_scalars ℝ
  have hYS : ∀ p q, ContDiffAt ℝ 2 (fun t => (((τ t).map Complex.im).map Complex.ofReal) p q) 0 := by
    intro p q
    simp only [Matrix.map_apply]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (Complex.imCLM.contDiff.contDiffAt.comp _ (hτS p q))
  have hY0 : ((τ 0).map Complex.im).PosDef := (key (c 0) (by rw [hc0]; exact hb0)).2.1
  have hYd : (((τ 0).map Complex.im).map Complex.ofReal).det ≠ 0 :=
    (AnalyticReference.An.H.posDef_ofReal hY0).det_pos.ne'
  have hXS := contDiffAt_two_inv_apply hYS hYd
  have hVHS : ∀ p q, ContDiffAt ℝ 2 (fun t => (V t)ᴴ p q) 0 := by
    intro p q
    simp only [Matrix.conjTranspose_apply]
    exact (Complex.conjCLE.contDiff.contDiffAt).comp _ (hVS q p)
  have hΓS : ∀ p q, ContDiffAt ℝ 2 (fun t => ((Real.pi : ℂ) •
      (V t * (((τ t).map Complex.im).map Complex.ofReal)⁻¹ * (V t)ᴴ)) p q) 0 := by
    intro p q
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact contDiffAt_const.mul (contDiffAt_two_mul_apply (contDiffAt_two_mul_apply hVS hXS) hVHS p q)
  have hΓ0 : ((Real.pi : ℂ) • (V 0 * (((τ 0).map Complex.im).map Complex.ofReal)⁻¹ * (V 0)ᴴ)).PosDef := by
    have h1 := ((AnalyticReference.An.H.posDef_ofReal hY0).inv).mul_mul_conjTranspose_same hinj
    have hp : (0 : ℂ) < (Real.pi : ℂ) := Complex.zero_lt_real.mpr Real.pi_pos
    exact h1.smul hp
  have hfeq : (fun t => Real.log (HodgeMetric.periodGram L U (c t)).det.re) =ᶠ[𝓝 0]
      fun t => Real.log ((Real.pi : ℂ) •
        (V t * (((τ t).map Complex.im).map Complex.ofReal)⁻¹ * (V t)ᴴ)).det.re := by
    filter_upwards [hball] with t ht
    rw [← Matrix.det_transpose, hgram' t ht]
  have hCD : ContDiffAt ℝ 2 (fun t => Real.log (HodgeMetric.periodGram L U (c t)).det.re) 0 :=
    (AnalyticReference.An.H.contDiffAt_logdet hΓS hΓ0).congr_of_eventuallyEq hfeq
  refine AnalyticReference.An.H.psh_core (τ := τ) (V := V) ((r : ℝ) * Real.log Real.pi) hτA hVA hinj hImτ hCD ?_
  filter_upwards [hball] with t ht hpd
  rw [← Matrix.det_transpose, hgram' t ht, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Real.log_mul (pow_ne_zero _ Real.pi_pos.ne') (AnalyticReference.An.det_re_pos hpd).ne',
    Real.log_pow]
end AnalyticReference.An.H
