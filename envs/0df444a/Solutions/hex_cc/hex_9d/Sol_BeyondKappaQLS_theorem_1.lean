-- Prove2me | solution 1 for BeyondKappaQLS.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T10:09:50.761775+00:00
-- url     : https://prove2.me/submissions/44b9659a-3aa7-4692-b96d-3c22913635bc

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD

open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 3000000


private theorem finite_cutoff_critical {ι : Type*} [Fintype ι]
    (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i) (F : ℝ → ℝ) (hmono : Monotone F)
    (ε : ℝ) (hsmall : ∀ t, (∀ i, t < σ i) → F t ≤ ε)
    (hstep : ∀ t u, (∀ i, σ i ≤ t ↔ σ i ≤ u) → F t = F u)
    (hex : ∃ t, ε < F t) :
    ∃ i, 0 < σ i ∧ ∀ t, ε < F t ↔ σ i ≤ t := by
  classical
  have hmode (t : ℝ) (ht : ε < F t) : ∃ i, σ i ≤ t ∧ ε < F (σ i) := by
    let smaller := Finset.univ.filter (fun i => σ i ≤ t)
    have hsm : smaller.Nonempty := by
      by_contra hn
      have hu (i : ι) : t < σ i := by
        apply lt_of_not_ge
        intro hi
        exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact ht.not_ge (hsmall t hu)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image smaller σ hsm
    have hjt : σ j ≤ t := (Finset.mem_filter.mp hj).2
    have heq : F t = F (σ j) :=
      hstep t (σ j) fun i =>
        ⟨fun hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
          fun hi => hi.trans hjt⟩
    exact ⟨j, hjt, heq ▸ ht⟩
  let bad := Finset.univ.filter (fun i => ε < F (σ i))
  have hbad : bad.Nonempty := by
    obtain ⟨t, ht⟩ := hex
    obtain ⟨i, _, hi⟩ := hmode t ht
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image bad σ hbad
  refine ⟨j, hσ j, fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨i, hit, hi⟩ := hmode t ht
    exact (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)).trans hit
  · intro h
    exact ((Finset.mem_filter.mp hj).2 : ε < F (σ j)).trans_le (hmono h)

private theorem inv_of_critical_cutoff (F : ℝ → ℝ) (ε c : ℝ) (hc : 0 < c)
    (hcritical : ∀ t, ε < F t ↔ c ≤ t) :
    sSup {k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧ ε < F t} = c⁻¹ ∧
    sInf {k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧ F t ≤ ε} = c⁻¹ := by
  let U : Set ℝ := {k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧ ε < F t}
  let L : Set ℝ := {k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧ F t ≤ ε}
  change sSup U = c⁻¹ ∧ sInf L = c⁻¹
  have hUc : c⁻¹ ∈ U := ⟨c,hc,rfl,(hcritical c).mpr le_rfl⟩
  have hUle : ∀ x ∈ U, x ≤ c⁻¹ := by
    rintro x ⟨t,ht,rfl,hFt⟩
    exact inv_anti₀ hc ((hcritical t).mp hFt)
  have hLlt (t : ℝ) : F t ≤ ε ↔ t < c := by
    rw [← not_lt, hcritical, not_le]
  have hLne : L.Nonempty := by
    have h1 : 0 < c/2 := by linarith
    have h2 : c/2 < c := by linarith
    exact ⟨(c/2)⁻¹,c/2,h1,rfl,(hLlt _).mpr h2⟩
  have hLle : ∀ x ∈ L, c⁻¹ ≤ x := by
    rintro x ⟨t,ht,rfl,hFt⟩
    exact (inv_strictAnti₀ ht ((hLlt t).mp hFt)).le
  constructor
  · exact le_antisymm (csSup_le ⟨_,hUc⟩ hUle) (le_csSup ⟨_,hUle⟩ hUc)
  · refine le_antisymm ?_ (le_csInf hLne hLle)
    by_contra! h
    let r := (c⁻¹ + sInf L) / 2
    have hc' : 0 < c⁻¹ := inv_pos.mpr hc
    have hcr : c⁻¹ < r := by dsimp [r]; linarith
    have hrL : r < sInf L := by dsimp [r]; linarith
    have hrt : r⁻¹ < c := by simpa only [inv_inv] using inv_strictAnti₀ hc' hcr
    have hre : r ∈ L :=
      ⟨r⁻¹, inv_pos.mpr (hc'.trans hcr), (inv_inv r).symm, (hLlt _).mpr hrt⟩
    exact hrL.not_ge (csInf_le ⟨_,hLle⟩ hre)

open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem right_projector_nested {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (S T : Set ℝ) (hST : S ⊆ T) (v : n → ℂ) :
    vnorm (svProjRight A S *ᵥ v) ≤ vnorm (svProjRight A T *ᵥ v) := by
  let G := Aᴴ * A
  let f (R : Set ℝ) (μ : ℝ) := R.indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)
  let PS := svProjRight A S
  let PT := svProjRight A T
  have hH : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hfinite : (spectrum ℝ G).Finite := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hc (R : Set ℝ) : ContinuousOn (f R) (spectrum ℝ G) := hfinite.continuousOn _
  have hproj : PS * PT = PS := by
    change cfc (f S) G * cfc (f T) G = cfc (f S) G
    rw [← cfc_mul (f S) (f T) G (hc S) (hc T)]
    apply cfc_congr
    intro μ _
    by_cases h : Real.sqrt μ ∈ S
    · simp only [f, Set.indicator_of_mem h, Set.indicator_of_mem (hST h), one_mul]
    · simp only [f, Set.indicator_of_notMem h, zero_mul]
  have hn : ‖PS‖ ≤ 1 := by
    change ‖cfc (f S) G‖ ≤ 1
    apply norm_cfc_le zero_le_one
    intro μ _
    by_cases h : Real.sqrt μ ∈ S
    · simp only [f, Set.indicator_of_mem h, norm_one, le_refl]
    · simp only [f, Set.indicator_of_notMem h, norm_zero, zero_le_one]
  have hbound := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) PS).le_opNorm
    (WithLp.toLp 2 (PT *ᵥ v) : EuclideanSpace ℂ n)
  rw [Matrix.toEuclideanCLM_toLp, mulVec_mulVec, hproj, Matrix.l2_opNorm_toEuclideanCLM] at hbound
  change vnorm (PS *ᵥ v) ≤ ‖PS‖ * vnorm (PT *ᵥ v) at hbound
  refine hbound.trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (show 0 ≤ vnorm (PT *ᵥ v) from norm_nonneg _)
open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 900000
private theorem norm_nonneg_v {n : Type*} [Fintype n] (x : n → ℂ) : 0 ≤ vnorm x :=
  norm_nonneg _

private theorem vnorm_smul_eq {n : Type*} [Fintype n] (c : ℂ) (x : n → ℂ) :
    vnorm (c • x) = ‖c‖ * vnorm x := by
  simp only [vnorm, WithLp.toLp_smul, norm_smul]

private theorem vnorm_zero_iff {n : Type*} [Fintype n] (x : n → ℂ) :
    vnorm x = 0 ↔ x = 0 := by
  simp [vnorm]

private theorem vnorm_normalize {n : Type*} [Fintype n] (x : n → ℂ) (hx : x ≠ 0) :
    vnorm (BeyondKappaQLS.normalize x) = 1 := by
  have hp : 0 < vnorm x := lt_of_le_of_ne (norm_nonneg_v x)
    (Ne.symm fun h => hx ((vnorm_zero_iff x).mp h))
  rw [BeyondKappaQLS.normalize, vnorm_smul_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact inv_mul_cancel₀ hp.ne'


private theorem eff_cut_characterization {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : IsUnit A) (hA1 : opNorm A ≤ 1)
    (b : Fin N → ℂ) (hb : vnorm b = 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let z := BeyondKappaQLS.normalize (BeyondKappaQLS.solution A b)
    let e := effCond A b ε
    0 < e ∧ e = sInf {k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧
      vnorm (svProjRight A (Set.Icc 0 t) *ᵥ z) ≤ ε} ∧
      vnorm (svProjRight A (Set.Ico 0 e⁻¹) *ᵥ z) ≤ ε ∧
      ε < vnorm (svProjRight A (Set.Icc 0 e⁻¹) *ᵥ z) := by
  classical
  set G := Aᴴ * A
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  have hpd : G.PosDef := hps.posDef_iff_isUnit.mpr hunit
  let H := hps.isHermitian
  let σ : Fin N → ℝ := fun i => Real.sqrt (H.eigenvalues i)
  have heigpos (i : Fin N) : 0 < H.eigenvalues i := hpd.eigenvalues_pos i
  have hσ0 (i : Fin N) : 0 < σ i := Real.sqrt_pos.2 (heigpos i)
  have hσ1 (i : Fin N) : σ i ≤ 1 := by
    have hv : ‖H.eigenvectorBasis i‖ = 1 := H.eigenvectorBasis.orthonormal.1 i
    have hEV : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) G (H.eigenvectorBasis i) =
        H.eigenvalues i • H.eigenvectorBasis i := by
      apply WithLp.ofLp_injective
      simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] using H.mulVec_eigenvectorBasis i
    have hh := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) G).le_opNorm (H.eigenvectorBasis i)
    rw [hEV, norm_smul, hv, mul_one, mul_one, Real.norm_of_nonneg (heigpos i).le,
      Matrix.l2_opNorm_toEuclideanCLM] at hh
    have hnorm : ‖A‖ ≤ 1 := hA1
    change H.eigenvalues i ≤ ‖Aᴴ * A‖ at hh
    rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hh
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [norm_nonneg A, mul_nonneg (norm_nonneg A) (sub_nonneg.mpr hnorm)]
  let U : Matrix (Fin N) (Fin N) ℂ := H.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  let coef (S : Set ℝ) (i : Fin N) : ℂ := if σ i ∈ S then 1 else 0
  have hproj (S : Set ℝ) (v : Fin N → ℂ) :
      svProjRight A S *ᵥ v = U *ᵥ (diagonal (coef S) *ᵥ (star U *ᵥ v)) := by
    unfold svProjRight
    change cfc _ G *ᵥ v = _
    rw [H.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [← mulVec_mulVec]
    have hd : (RCLike.ofReal ∘ (fun s : ℝ => S.indicator (fun _ => (1 : ℝ)) (Real.sqrt s)) ∘
        H.eigenvalues) = coef S := by
      funext i
      change (RCLike.ofReal (S.indicator (fun _ => (1 : ℝ)) (σ i)) : ℂ) = coef S i
      by_cases hi : σ i ∈ S <;> simp [coef, Set.indicator, hi]
    rw [hd]
  have hfull (v : Fin N → ℂ) : svProjRight A (Set.Icc 0 1) *ᵥ v = v := by
    rw [hproj]
    have hd : diagonal (coef (Set.Icc 0 1)) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [coef, (hσ0 i).le, hσ1 i]
    rw [hd, one_mulVec, mulVec_mulVec, hU, one_mulVec]
  set x := BeyondKappaQLS.solution A b
  have hx : x ≠ 0 := by
    intro h
    have hAx : A *ᵥ x = b := by
      rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
        A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
    rw [h, mulVec_zero] at hAx
    rw [← hAx] at hb
    simp [vnorm] at hb
  set z := BeyondKappaQLS.normalize x
  have hz : vnorm z = 1 := vnorm_normalize _ hx

  let F : ℝ → ℝ := fun t => vnorm (svProjRight A (Set.Icc 0 t) *ᵥ z)
  have hmono : Monotone F := by
    intro t u htu
    apply right_projector_nested A (Set.Icc 0 t) (Set.Icc 0 u) _ z
    intro q hq
    exact Set.mem_Icc.mpr ⟨hq.1, hq.2.trans htu⟩
  have hzero (t : ℝ) (ht : ∀ i, t < σ i) : F t ≤ ε := by
    have hz0 : coef (Set.Icc 0 t) = 0 := by
      funext i
      simp [coef, not_le.mpr (ht i)]
    change vnorm (svProjRight A (Set.Icc 0 t) *ᵥ z) ≤ ε
    rw [hproj, hz0, show diagonal (0 : Fin N → ℂ) = 0 from Matrix.diagonal_zero,
      zero_mulVec, mulVec_zero]
    simpa [vnorm] using hε0.le
  have hsteps (t u : ℝ) (hs : ∀ i, σ i ≤ t ↔ σ i ≤ u) : F t = F u := by
    have hd : coef (Set.Icc 0 t) = coef (Set.Icc 0 u) := by
      funext i
      simp [coef, (hσ0 i).le, hs i]
    change vnorm (svProjRight A (Set.Icc 0 t) *ᵥ z) =
      vnorm (svProjRight A (Set.Icc 0 u) *ᵥ z)
    rw [hproj, hproj, hd]
  have he : ∃ t, ε < F t := by
    refine ⟨1, ?_⟩
    change ε < vnorm (svProjRight A (Set.Icc 0 1) *ᵥ z)
    rwa [hfull, hz]
  obtain ⟨j, hj0, hc⟩ := finite_cutoff_critical σ hσ0 F hmono ε hzero hsteps he
  have hi := inv_of_critical_cutoff F ε (σ j) hj0 hc
  have hs : effCond A b ε = (σ j)⁻¹ := hi.1
  have heq : effCond A b ε = sInf {k : ℝ | ∃ t : ℝ, 0 < t ∧ k = t⁻¹ ∧ F t ≤ ε} :=
    hs.trans hi.2.symm
  have hstrict : vnorm (svProjRight A (Set.Ico 0 (σ j)) *ᵥ z) ≤ ε := by
    let J := Finset.univ.filter (fun i : Fin N => σ i < σ j)
    by_cases hJ : J.Nonempty
    · obtain ⟨k, hk, hm⟩ := Finset.exists_max_image J σ hJ
      have hkj : σ k < σ j := (Finset.mem_filter.mp hk).2
      have hd : coef (Set.Ico 0 (σ j)) = coef (Set.Icc 0 (σ k)) := by
        funext i
        have he : σ i < σ j ↔ σ i ≤ σ k :=
          ⟨fun h => hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
            fun h => h.trans_lt hkj⟩
        simp [coef, (hσ0 i).le, he]
      have hf : vnorm (svProjRight A (Set.Ico 0 (σ j)) *ᵥ z) = F (σ k) := by
        change _ = vnorm (svProjRight A (Set.Icc 0 (σ k)) *ᵥ z)
        rw [hproj, hproj, hd]
      rw [hf, ← not_lt, hc]
      exact hkj.not_ge
    · have hd : coef (Set.Ico 0 (σ j)) = 0 := by
        funext i
        have hn : ¬ σ i < σ j := fun h => hJ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        simp [coef, hn]
      rw [hproj, hd, show diagonal (0 : Fin N → ℂ) = 0 from Matrix.diagonal_zero,
        zero_mulVec, mulVec_zero]
      simpa [vnorm] using hε0.le
  refine ⟨by rw [hs]; exact inv_pos.mpr hj0, heq, ?_, ?_⟩
  · rwa [hs, inv_inv]
  · rw [hs, inv_inv]
    exact (hc (σ j)).mpr le_rfl




open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem svt_gram_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A) (t : ℝ) :
    (svtInv A t)ᴴ * svtInv A t =
      cfc (fun μ : ℝ => μ ^ (-t)) (Aᴴ * A) := by
  let G := Aᴴ * A
  let f : ℝ → ℝ := fun μ => μ ^ (-(t - 1) / 2)
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  have hpd : G.PosDef := hps.posDef_iff_isUnit.mpr hunit
  let H := hps.isHermitian
  have hsp : ∀ μ ∈ spectrum ℝ G, 0 < μ := by
    intro μ hμ
    rw [H.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨i,rfl⟩ := hμ
    exact hpd.eigenvalues_pos i
  have hf (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ G) := by
    have hfin : (spectrum ℝ G).Finite := by
      rw [H.spectrum_real_eq_range_eigenvalues]
      exact Set.finite_range _
    exact hfin.continuousOn _
  have hu : (cfc f G)ᴴ = cfc f G := by
    change star (cfc f G) = cfc f G
    simpa using (cfc_star f G).symm
  have hinv : A⁻¹ * (A⁻¹)ᴴ = cfc (fun μ : ℝ => μ⁻¹) G := by
    rw [cfc_ringInverse_id (R := ℝ) G hunit H.isSelfAdjoint, ← Matrix.nonsing_inv_eq_ringInverse]
    rw [show G = Aᴴ * A from rfl, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
  change (((A⁻¹)ᴴ * cfc f G)ᴴ * ((A⁻¹)ᴴ * cfc f G)) = _
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hu]
  have heq : cfc f G * A⁻¹ * ((A⁻¹)ᴴ * cfc f G) =
      cfc f G * (A⁻¹ * (A⁻¹)ᴴ) * cfc f G := by simp [Matrix.mul_assoc]
  rw [heq, hinv, ← cfc_mul f (fun μ : ℝ => μ⁻¹) G (hf _) (hf _),
    ← cfc_mul (fun μ : ℝ => f μ * μ⁻¹) f G (hf _) (hf _)]
  apply cfc_congr
  intro μ hμ
  have hp := hsp μ hμ
  change μ ^ (-(t-1)/2) * μ⁻¹ * μ ^ (-(t-1)/2) = μ ^ (-t)
  rw [← Real.rpow_neg_one μ, ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  ring

open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem cfc_quadratic_weights {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (H : G.IsHermitian) (f : ℝ → ℝ) (v : n → ℂ) :
    let U : Matrix n n ℂ := H.eigenvectorUnitary
    let c := star U *ᵥ v
    (star v ⬝ᵥ (cfc f G *ᵥ v)).re =
      ∑ i, f (H.eigenvalues i) * ‖c i‖^2 := by
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  let c := star U *ᵥ v
  let coeff : n → ℂ := fun i => (f (H.eigenvalues i) : ℂ)
  change (star v ⬝ᵥ (cfc f G *ᵥ v)).re = _
  have hG : cfc f G = U * diagonal coeff * star U := by
    rw [H.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hc : star c = star v ᵥ* U := by
    change star (star U *ᵥ v) = _
    rw [star_mulVec, ← star_eq_conjTranspose, star_star]
  rw [hG]
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec, ← hc]
  change (star c ⬝ᵥ (diagonal coeff *ᵥ c)).re = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (star (c i) * ((f (H.eigenvalues i) : ℂ) * c i)).re = _
  rw [show star (c i) * ((f (H.eigenvalues i) : ℂ) * c i) =
        (f (H.eigenvalues i) : ℂ) * (c i * star (c i)) by ring]
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem vnorm_mulVec_sq_gram {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (v : n → ℂ) :
    vnorm (B *ᵥ v)^2 = (star v ⬝ᵥ ((Bᴴ * B) *ᵥ v)).re := by
  have h (x : n → ℂ) : star x ⬝ᵥ x = (vnorm x : ℂ)^2 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, vnorm]
    rfl
  calc
    _ = (star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)).re := by
      rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = _ := by rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]

open Matrix BeyondKappaQLS
open scoped Matrix.Norms.L2Operator ComplexOrder

open Classical in
private theorem svd_weight_moments {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A) (v : n → ℂ) :
    let G := Aᴴ * A
    let H := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
    let U : Matrix n n ℂ := H.eigenvectorUnitary
    let w := fun i => ‖(star U *ᵥ v) i‖^2
    (∑ i, w i) = vnorm v ^ 2 ∧
    (∀ t : ℝ, vnorm (svtInv A t *ᵥ v)^2 = ∑ i, (H.eigenvalues i) ^ (-t) * w i) ∧
    ∀ S : Set ℝ, vnorm (svProjRight A S *ᵥ v)^2 =
      ∑ i, if Real.sqrt (H.eigenvalues i) ∈ S then w i else 0 := by
  classical
  let G := Aᴴ * A
  let H := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let U : Matrix n n ℂ := H.eigenvectorUnitary
  let w := fun i => ‖(star U *ᵥ v) i‖^2
  change (∑ i, w i) = vnorm v ^ 2 ∧
    (∀ t : ℝ, vnorm (svtInv A t *ᵥ v)^2 = ∑ i, (H.eigenvalues i) ^ (-t) * w i) ∧
    ∀ S : Set ℝ, vnorm (svProjRight A S *ᵥ v)^2 =
      ∑ i, if Real.sqrt (H.eigenvalues i) ∈ S then w i else 0
  constructor
  · have hh := cfc_quadratic_weights G H (fun _ => 1) v
    rw [cfc_const_one ℝ G H.isSelfAdjoint, one_mulVec] at hh
    have hq := vnorm_mulVec_sq_gram (1 : Matrix n n ℂ) v
    rw [one_mulVec, conjTranspose_one, one_mul, one_mulVec] at hq
    rw [← hq] at hh
    simpa only [w, U, one_mul] using hh.symm
  constructor
  · intro t
    rw [vnorm_mulVec_sq_gram, svt_gram_eq A hA t]
    exact cfc_quadratic_weights G H (fun μ => μ ^ (-t)) v
  · intro S
    let f : ℝ → ℝ := fun μ => S.indicator (fun _ => (1 : ℝ)) (Real.sqrt μ)
    let P := svProjRight A S
    have hp : P = cfc f G := rfl
    have hP : Pᴴ * P = P := by
      rw [hp]
      have hh : (cfc f G)ᴴ = cfc f G := by
        change star (cfc f G) = cfc f G
        simpa using (cfc_star f G).symm
      have hfin : (spectrum ℝ G).Finite := by
        rw [H.spectrum_real_eq_range_eigenvalues]
        exact Set.finite_range _
      have hf : ContinuousOn f (spectrum ℝ G) := hfin.continuousOn _
      rw [hh, ← cfc_mul f f G hf hf]
      apply cfc_congr
      intro μ _
      by_cases h : Real.sqrt μ ∈ S
      · simp only [f, Set.indicator_of_mem h, one_mul]
      · simp only [f, Set.indicator_of_notMem h, zero_mul]
    change vnorm (P *ᵥ v)^2 = _
    rw [vnorm_mulVec_sq_gram, hP, hp]
    rw [cfc_quadratic_weights G H f v]
    apply Finset.sum_congr rfl
    intro i _
    change f (H.eigenvalues i) * w i = _
    by_cases h : Real.sqrt (H.eigenvalues i) ∈ S
    · simp only [f, Set.indicator_of_mem h, h, if_true, one_mul]
    · simp only [f, Set.indicator_of_notMem h, h, if_false, zero_mul]


-- Source-checked proof draft; compile against the pin before incorporating it.
private theorem negativePowerMean_mono {ι : Type*} [Fintype ι]
    (eig w : ι → ℝ) (heig : ∀ i, 0 < eig i) (hw : ∀ i, 0 ≤ w i)
    (htot : (∑ i, w i) = 1) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    (∑ i, w i * eig i ^ (-s)) ^ (1 / (2*s)) ≤
      (∑ i, w i * eig i ^ (-t)) ^ (1 / (2*t)) := by
  have ht : 0 < t := hs.trans_le hst
  let z : ι → ℝ := fun i => eig i ^ (-t)
  have hz (i : ι) : 0 ≤ z i := Real.rpow_nonneg (heig i).le _
  have hJ := (Real.concaveOn_rpow (div_nonneg hs.le ht.le)
      ((div_le_iff₀ ht).mpr (by simpa using hst))).le_map_sum
    (t := Finset.univ) (w := w) (p := z) (fun i _ => hw i) htot (fun i _ => hz i)
  have hpoint (i : ι) : z i ^ (s/t) = eig i ^ (-s) := by
    dsimp [z]
    rw [← Real.rpow_mul (heig i).le]
    congr 1
    field_simp
  simp only [smul_eq_mul, hpoint] at hJ
  have h0 : 0 ≤ ∑ i, w i * eig i ^ (-s) := Finset.sum_nonneg
    fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (heig i).le _)
  have h1 : 0 ≤ ∑ i, w i * z i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hz i)
  have hh := Real.rpow_le_rpow h0 hJ (by positivity : 0 ≤ (1:ℝ) / (2*s))
  rw [← Real.rpow_mul h1] at hh
  have he : (s/t) * (1/(2*s)) = 1/(2*t) := by field_simp
  simpa only [z, he] using hh


private theorem vp_power_sq (a : ℝ) (ha : 0 ≤ a) (t : ℝ) (ht : 0 < t) :
    (a ^ 2) ^ (1 / (2*t)) = a ^ (1/t) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  push_cast
  field_simp

private theorem vp_root_mono {a b t : ℝ} (ha : 0 ≤ a) (hab : a ^ (2*t) ≤ b)
    (ht : 0 < t) : a ≤ b ^ (1 / (2*t)) := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg ha (2*t)) hab
    (show 0 ≤ 1 / (2*t) by positivity)
  rw [← Real.rpow_mul ha, show (2*t) * (1/(2*t)) = 1 by field_simp, Real.rpow_one] at h
  exact h

private theorem vp_cut_bound {ι : Type*} [Fintype ι] (eig w : ι → ℝ)
    (heig : ∀ i, 0 < eig i) (hw : ∀ i, 0 ≤ w i) (e ε t a : ℝ)
    (he : 0 < e) (hε : 0 < ε) (ht : 0 < t) (ha : 0 ≤ a)
    (hc : ε ^ 2 ≤ ∑ i, if Real.sqrt (eig i) ∈ Set.Icc 0 e⁻¹ then w i else 0)
    (hm : a^2 = ∑ i, eig i ^ (-t) * w i) :
    e ≤ (a/ε) ^ (1/t) := by
  classical
  have hterm (i : ι) :
      e ^ (2*t) * (if Real.sqrt (eig i) ∈ Set.Icc 0 e⁻¹ then w i else 0) ≤
        eig i ^ (-t) * w i := by
    split_ifs with hi
    · apply mul_le_mul_of_nonneg_right _ (hw i)
      have hs : eig i ≤ (e⁻¹)^2 := by
        rw [← Real.sq_sqrt (heig i).le]
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr he.le)).mpr hi.2
      have hr := Real.rpow_le_rpow_of_nonpos (heig i) hs (neg_nonpos.mpr ht.le)
      have hpow : (((e⁻¹)^2 : ℝ)) ^ (-t) = e^(2*t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr he.le),
          ← Real.rpow_neg_one e, ← Real.rpow_mul he.le]
        congr 1
        push_cast
        ring
      rwa [hpow] at hr
    · exact by simpa using mul_nonneg (Real.rpow_nonneg (heig i).le (-t)) (hw i)
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum, ← hm] at hh
  have hl := (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg he.le (2*t))).trans hh
  have hab : e ^ (2*t) ≤ (a/ε)^2 := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hε 2)).mpr hl
  have hh := vp_root_mono he.le hab ht
  rw [vp_power_sq (a/ε) (div_nonneg ha hε.le) t ht] at hh
  exact hh

private theorem vp_cap_bound {ι : Type*} [Fintype ι] (eig w : ι → ℝ)
    (heig : ∀ i, 0 < eig i) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i,w i = 1)
    (a k t : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) (ht : 0 < t)
    (hcap : ∀ i, (eig i)⁻¹ ≤ k^2) (hm : a^2 = ∑ i, (eig i)^(-t) * w i) :
    a ^ (1/t) ≤ k := by
  have hterm (i : ι) : (eig i)^(-t) * w i ≤ k^(2*t) * w i := by
    apply mul_le_mul_of_nonneg_right _ (hw i)
    have hh := Real.rpow_le_rpow (inv_nonneg.mpr (heig i).le) (hcap i) ht.le
    rw [← Real.rpow_neg_one (eig i), ← Real.rpow_mul (heig i).le,
      ← Real.rpow_natCast, ← Real.rpow_mul hk] at hh
    simpa using hh
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← hm, ← Finset.mul_sum, hsum, mul_one] at hh
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ a ^ 2) hh
    (by positivity : 0 ≤ (1:ℝ)/(2*t))
  rw [vp_power_sq a ha t ht, ← Real.rpow_mul hk,
    show (2*t)*(1/(2*t)) = 1 by field_simp, Real.rpow_one] at hr
  exact hr

private theorem vp_log_choice (ε : ℝ) (hε : 0 < ε) (he : ε < Real.exp (-1)) :
    let L := Real.log (1 / ε)
    let t := L / Real.log L
    0 < t ∧ (1/ε) ^ (1/t) = L := by
  let L := Real.log (1/ε)
  have hp : 0 < 1/ε := by positivity
  have hh : Real.exp 1 < 1/ε := by
    have h := inv_strictAnti₀ hε he
    rw [Real.exp_neg, inv_inv] at h
    simpa [one_div] using h
  have hL : 1 < L := by
    change 1 < Real.log (1/ε)
    exact (Real.lt_log_iff_exp_lt hp).mpr hh
  have htL : 0 < L := lt_trans zero_lt_one hL
  have hlog : 0 < Real.log L := Real.log_pos hL
  change 0 < L / Real.log L ∧ (1/ε) ^ (1/(L / Real.log L)) = L
  refine ⟨div_pos htL hlog, ?_⟩
  rw [Real.rpow_def_of_pos hp]
  change Real.exp (L * (1 / (L / Real.log L))) = L
  rw [show L * (1 / (L / Real.log L)) = Real.log L by field_simp, Real.exp_log htL]

private theorem vp_anti_factor (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictAntiOn (fun t : ℝ => (1 / ε) ^ (1 / t)) (Set.Ioi 0) ∧
    Filter.Tendsto (fun t : ℝ => (1 / ε) ^ (1 / t)) Filter.atTop (nhds 1) := by
  have hb : 1 < 1/ε := (lt_div_iff₀ hε0).mpr (by simpa)
  constructor
  · intro s hs t ht hst
    exact Real.rpow_lt_rpow_of_exponent_lt hb (by simpa only [one_div] using inv_strictAnti₀ hs hst)
  · have hc := (Real.continuousAt_const_rpow (a := 1/ε) (b := 0)
       (show (1:ℝ)/ε ≠ 0 by positivity)).tendsto.comp
       (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0))
    change Filter.Tendsto (fun t : ℝ => (1/ε) ^ t⁻¹) Filter.atTop
      (nhds ((1/ε) ^ (0:ℝ))) at hc
    rw [Real.rpow_zero] at hc
    simpa only [one_div] using hc

private theorem vp_inv_power_pos {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (H : G.IsHermitian) (hu : IsUnit G)
    (hpos : ∀ μ ∈ spectrum ℝ G, 0 ≤ μ) (k : ℕ) :
    cfc (fun μ : ℝ => μ ^ (-(k : ℝ))) G = G⁻¹ ^ k := by
  have hf : ContinuousOn (fun μ : ℝ => μ⁻¹) (spectrum ℝ G) := by
    rw [H.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  calc
    _ = cfc (fun μ : ℝ => (μ⁻¹)^k) G := by
      apply cfc_congr
      intro μ hμ
      change μ ^ (-(k : ℝ)) = (μ⁻¹)^k
      rw [Real.rpow_neg (hpos μ hμ), Real.rpow_natCast, inv_pow]
    _ = (cfc (fun μ : ℝ => μ⁻¹) G)^k := cfc_pow _ k G hf H.isSelfAdjoint
    _ = _ := by
      rw [cfc_ringInverse_id (R := ℝ) G hu H.isSelfAdjoint, ← Matrix.nonsing_inv_eq_ringInverse]

private theorem vp_inv_eig_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A) :
    let H := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
    ∀ i, (H.eigenvalues i)⁻¹ ≤ (opNorm A⁻¹)^2 := by
  let G := Aᴴ * A
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  let H := hps.isHermitian
  let Ginv := G⁻¹
  change ∀ i : n, (H.eigenvalues i)⁻¹ ≤ _
  intro i
  have he : 0 < H.eigenvalues i := (hps.posDef_iff_isUnit.mpr hunit).eigenvalues_pos i
  let v : EuclideanSpace ℂ n := H.eigenvectorBasis i
  have hv : ‖v‖ = 1 := H.eigenvectorBasis.orthonormal.1 i
  have hGv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) G v = H.eigenvalues i • v := by
    apply WithLp.ofLp_injective
    simpa only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul] using H.mulVec_eigenvectorBasis i
  have hiGv : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Ginv v = (H.eigenvalues i)⁻¹ • v := by
    let M := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
    change M Ginv v = _
    have hu : M Ginv (M G v) = v := by
      change (M Ginv * M G) v = v
      rw [← map_mul, show Ginv*G = 1 from
        G.nonsing_inv_mul (G.isUnit_iff_isUnit_det.mp hunit), map_one]
      rfl
    change M G v = H.eigenvalues i • v at hGv
    rw [hGv, ContinuousLinearMap.map_smul_of_tower] at hu
    calc
      M Ginv v = ((H.eigenvalues i)⁻¹ * H.eigenvalues i) • M Ginv v := by
        rw [inv_mul_cancel₀ he.ne', one_smul]
      _ = (H.eigenvalues i)⁻¹ • v := by rw [mul_smul, hu]
  have hb := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Ginv).le_opNorm v
  rw [hiGv, norm_smul, hv, mul_one, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr he.le),
    Matrix.l2_opNorm_toEuclideanCLM] at hb
  have hGinv : Ginv = A⁻¹ * (A⁻¹)ᴴ := by
    change (Aᴴ*A)⁻¹ = _
    rw [Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
  rw [hGinv] at hb
  have hnorm : ‖A⁻¹ * (A⁻¹)ᴴ‖ = (opNorm A⁻¹)^2 := by
    change ‖A⁻¹ * (A⁻¹)ᴴ‖ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A⁻¹‖ ^ 2
    rw [Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_conjTranspose A⁻¹, pow_two,
      ← Matrix.l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose]
  exact hb.trans_eq hnorm

private theorem vp_svt_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    svtInv A 1 = (A⁻¹)ᴴ := by
  unfold svtInv
  norm_num [Real.rpow_zero, cfc_const_one, (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.isSelfAdjoint]

private theorem vp_svt_odd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A) (k : ℕ) :
    svtInv A (2*(k:ℝ)+1) = (A⁻¹)ᴴ * ((Aᴴ * A)⁻¹)^k := by
  let G := Aᴴ*A
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  have hsp : ∀ μ ∈ spectrum ℝ G, 0 ≤ μ := by
    rw [hps.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro μ ⟨i,rfl⟩
    exact hps.eigenvalues_nonneg i
  unfold svtInv
  rw [show -(2 * (k : ℝ) + 1 - 1) / 2 = -(k : ℝ) by ring,
    vp_inv_power_pos G hps.isHermitian hunit hsp]

private theorem vp_svt_even {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : IsUnit A) (k : ℕ) (v : n → ℂ) :
    vnorm (svtInv A (2*(k:ℝ)) *ᵥ v) = vnorm (((Aᴴ * A)⁻¹)^k *ᵥ v) := by
  let G := Aᴴ*A
  have hps : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hunit : IsUnit G := (isUnit_star.mpr hA).mul hA
  have hsp : ∀ μ ∈ spectrum ℝ G, 0 ≤ μ := by
    rw [hps.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro μ ⟨i,rfl⟩
    exact hps.eigenvalues_nonneg i
  suffices he : vnorm (svtInv A (2*(k:ℝ)) *ᵥ v)^2 =
      vnorm (((Aᴴ * A)⁻¹)^k *ᵥ v)^2 by
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg_v _) (norm_nonneg_v _)).mp he.le)
      ((sq_le_sq₀ (norm_nonneg_v _) (norm_nonneg_v _)).mp he.ge)
  have hG : (G⁻¹)ᴴ = G⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hps.isHermitian.eq]
  rw [vnorm_mulVec_sq_gram, vnorm_mulVec_sq_gram, svt_gram_eq A hA,
    show 2 * (k : ℝ) = ((k+k:ℕ) : ℝ) by push_cast; ring,
    vp_inv_power_pos G hps.isHermitian hunit hsp]
  change (star v ⬝ᵥ ((G⁻¹ ^ (k+k)) *ᵥ v)).re =
    (star v ⬝ᵥ ((((G⁻¹)^k)ᴴ * (G⁻¹)^k) *ᵥ v)).re
  rw [← Matrix.star_eq_conjTranspose, star_pow, Matrix.star_eq_conjTranspose, hG, pow_add]

theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A) (hA1 : opNorm A ≤ 1)
    (κ : ℝ) (hκ : opNorm A⁻¹ ≤ κ) (b : Fin N → ℂ) (hb : vnorm b = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let xh := BeyondKappaQLS.normalize (BeyondKappaQLS.solution A b)
    let κeff := effCond A b ε
    -- (56)
    κeff = sInf {k : ℝ | ∃ σ : ℝ, 0 < σ ∧ k = σ⁻¹ ∧
      vnorm (svProjRight A (Set.Icc 0 σ) *ᵥ xh) ≤ ε} ∧
    -- (57)
    vnorm (svProjRight A (Set.Ico 0 κeff⁻¹) *ᵥ xh) ≤ ε ∧
    ε < vnorm (svProjRight A (Set.Icc 0 κeff⁻¹) *ᵥ xh) ∧
    -- (58)
    (∀ t : ℝ, 0 < t → κeff ≤ (vnorm (svtInv A t *ᵥ xh) / ε) ^ (1 / t)) ∧
    -- (59)
    (∀ t : ℕ, 0 < t →
      (Odd t → κeff ≤
        (vnorm (((A⁻¹)ᴴ * ((Aᴴ * A)⁻¹) ^ ((t - 1) / 2)) *ᵥ xh) / ε) ^ (1 / (t : ℝ))) ∧
      (Even t → κeff ≤ (vnorm (((Aᴴ * A)⁻¹) ^ (t / 2) *ᵥ xh) / ε) ^ (1 / (t : ℝ)))) ∧
    -- (60)
    κeff ≤ vnorm ((A⁻¹)ᴴ *ᵥ xh) / ε ∧
    -- (54)-(55): t = ln(1/ε) / ln ln(1/ε)
    (ε < Real.exp (-1) →
      0 < Real.log (1 / ε) / Real.log (Real.log (1 / ε)) ∧
      (1 / ε) ^ (1 / (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) = Real.log (1 / ε) ∧
      κeff ≤ vnorm (svtInv A (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) *ᵥ xh) ^
          (1 / (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) * Real.log (1 / ε)) ∧
    -- monotonicity in t
    MonotoneOn (fun t : ℝ => vnorm (svtInv A t *ᵥ xh) ^ (1 / t)) (Set.Ioi 0) ∧
    (∀ t : ℝ, 0 < t → vnorm (svtInv A t *ᵥ xh) ^ (1 / t) ≤ κ) ∧
    StrictAntiOn (fun t : ℝ => (1 / ε) ^ (1 / t)) (Set.Ioi 0) ∧
    Filter.Tendsto (fun t : ℝ => (1 / ε) ^ (1 / t)) Filter.atTop (nhds 1) := by
  classical
  dsimp only
  set z := BeyondKappaQLS.normalize (BeyondKappaQLS.solution A b)
  set e := effCond A b ε
  have hx : BeyondKappaQLS.solution A b ≠ 0 := by
    intro h
    have hAx : A *ᵥ BeyondKappaQLS.solution A b = b := by
      rw [BeyondKappaQLS.solution, mulVec_mulVec,
        A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]
    rw [h, mulVec_zero] at hAx
    rw [← hAx] at hb
    simp [vnorm] at hb
  have hz : vnorm z = 1 := vnorm_normalize _ hx
  obtain ⟨he, h56, h57a, h57b⟩ := eff_cut_characterization A hA hA1 b hb ε hε0 hε1
  have hps := Matrix.posSemidef_conjTranspose_mul_self A
  have hu : IsUnit (Aᴴ * A) := (isUnit_star.mpr hA).mul hA
  let H := hps.isHermitian
  let U : Matrix (Fin N) (Fin N) ℂ := H.eigenvectorUnitary
  let eig := H.eigenvalues
  let w : Fin N → ℝ := fun i => ‖(star U *ᵥ z) i‖^2
  have hpos (i : Fin N) : 0 < eig i := (hps.posDef_iff_isUnit.mpr hu).eigenvalues_pos i
  have hw (i : Fin N) : 0 ≤ w i := sq_nonneg _
  have hM := svd_weight_moments A hA z
  have hw1 : (∑ i, w i) = 1 := by
    have hh : (∑ i, w i) = vnorm z ^ 2 := hM.1
    simpa [hz] using hh
  have hm (t : ℝ) : vnorm (svtInv A t *ᵥ z)^2 = ∑ i, (eig i)^(-t) * w i := hM.2.1 t
  have hc : ε^2 ≤ ∑ i, if Real.sqrt (eig i) ∈ Set.Icc 0 e⁻¹ then w i else 0 := by
    calc
      ε^2 ≤ vnorm (svProjRight A (Set.Icc 0 e⁻¹) *ᵥ z)^2 :=
        (sq_le_sq₀ hε0.le (norm_nonneg_v _)).mpr h57b.le
      _ = _ := by
        rw [hM.2.2 (Set.Icc 0 e⁻¹)]
        apply Finset.sum_congr rfl
        intro i _
        change (@ite ℝ (Real.sqrt (eig i) ∈ Set.Icc 0 e⁻¹)
          (Classical.propDecidable _) (w i) 0) = _
        by_cases hi : Real.sqrt (eig i) ∈ Set.Icc 0 e⁻¹
        · simp only [if_pos hi]
        · simp only [if_neg hi]
  have h58 (t : ℝ) (ht : 0 < t) : e ≤ (vnorm (svtInv A t *ᵥ z) / ε) ^ (1 / t) :=
    vp_cut_bound eig w hpos hw e ε t _ he hε0 ht (norm_nonneg_v _) hc (hm t)
  have h59 (t : ℕ) (ht : 0 < t) :
      (Odd t → e ≤ (vnorm (((A⁻¹)ᴴ * ((Aᴴ*A)⁻¹)^((t-1)/2)) *ᵥ z)/ε)^(1/(t:ℝ))) ∧
      (Even t → e ≤ (vnorm ((((Aᴴ*A)⁻¹)^(t/2)) *ᵥ z)/ε)^(1/(t:ℝ))) := by
    have hbnd := h58 (t:ℝ) (by exact_mod_cast ht)
    constructor
    · rintro ⟨k,rfl⟩
      push_cast at hbnd
      rw [vp_svt_odd A hA] at hbnd
      have hk : (2*k+1-1)/2 = k := by omega
      simpa only [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_two] using hbnd
    · rintro ⟨k,hk⟩
      have htk : t = 2*k := by omega
      have hk2 : t/2 = k := by omega
      rw [htk, Nat.cast_mul, Nat.cast_two, vp_svt_even A hA] at hbnd
      rw [hk2, htk, Nat.cast_mul, Nat.cast_two]
      exact hbnd
  have h60 : e ≤ vnorm ((A⁻¹)ᴴ *ᵥ z)/ε := by
    simpa [vp_svt_one] using h58 1 (by norm_num)
  have hlog (hεe : ε < Real.exp (-1)) :
      0 < Real.log (1/ε) / Real.log (Real.log (1/ε)) ∧
      (1/ε) ^ (1 / (Real.log (1/ε) / Real.log (Real.log (1/ε)))) = Real.log (1/ε) ∧
      e ≤ vnorm (svtInv A (Real.log (1/ε) / Real.log (Real.log (1/ε))) *ᵥ z) ^
        (1 / (Real.log (1/ε) / Real.log (Real.log (1/ε)))) * Real.log (1/ε) := by
    let t := Real.log (1/ε) / Real.log (Real.log (1/ε))
    obtain ⟨ht, hL⟩ := vp_log_choice ε hε0 hεe
    change 0 < t at ht
    refine ⟨ht,hL,?_⟩
    change e ≤ vnorm (svtInv A t *ᵥ z)^(1/t) * Real.log (1/ε)
    have hh := h58 t ht
    change (1/ε)^(1/t) = Real.log (1/ε) at hL
    rw [show vnorm (svtInv A t *ᵥ z) / ε = vnorm (svtInv A t *ᵥ z) * (1/ε) by ring,
      Real.mul_rpow (norm_nonneg_v _) (by positivity : 0 ≤ (1:ℝ)/ε), hL] at hh
    exact hh
  have hmon : MonotoneOn (fun t : ℝ => vnorm (svtInv A t *ᵥ z) ^ (1/t)) (Set.Ioi 0) := by
    intro s hs t ht hst
    have hh := negativePowerMean_mono eig w hpos hw hw1 s t hs hst
    simp only [mul_comm (w _)] at hh
    rw [← hm s, ← hm t, vp_power_sq _ (norm_nonneg_v _) s hs,
      vp_power_sq _ (norm_nonneg_v _) t ht] at hh
    exact hh
  have hcap (t : ℝ) (ht : 0 < t) : vnorm (svtInv A t *ᵥ z) ^ (1/t) ≤ κ := by
    have hk : 0 ≤ opNorm A⁻¹ := norm_nonneg _
    exact (vp_cap_bound eig w hpos hw hw1 _ _ t (norm_nonneg_v _) hk ht (vp_inv_eig_bound A hA) (hm t)).trans hκ
  obtain ⟨hanti, hlim⟩ := vp_anti_factor ε hε0 hε1
  exact ⟨h56,h57a,h57b,h58,h59,h60,hlog,hmon,hcap,hanti,hlim⟩
