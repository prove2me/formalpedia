-- Prove2me | solution 1 for AgnGaussTomo.calibrated_gaussian_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T22:01:08.879705+00:00
-- url     : https://prove2.me/submissions/10931f42-2204-4286-af9f-97f437f15553

import Mathlib
import Theorems.hex_fd.hex_53.Thm_AgnGaussTomo_robust_gaussian_parameter_estimation
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_61.hex_72.Thm_AgnGaussTomo_gaussian_ordered_perturbation
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le
import Theorems.hex_1d.hex_b3.Thm_BosonicResources_lemma_A3
import Theorems.hex_6d.hex_cd.Thm_AgnGaussTomo_heterodyne_covariance_inflation
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss

namespace AgnGaussTomo.CalibratedFinish
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT BosonicLearn BosonicResources
open scoped ENNReal Matrix MatrixOrder InnerProductSpace
noncomputable section
private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- Lemma A.3 on arbitrary finite coordinate types. Coordinates can be grouped or interleaved
without affecting the bound. -/
private lemma gaussian_geometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 u) A)
      (multivariateGaussian (WithLp.toLp 2 v) B) ≤ t) (ht' : t ≤ 1/600) :
    Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ 200*t ∧
    Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))) ≤ 200*t := by
  let e := Fintype.equivFin ι
  let P := multivariateGaussian (WithLp.toLp 2 u) A
  let Q := multivariateGaussian (WithLp.toLp 2 v) B
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have ht2 := tv_map_contraction L L.continuous.measurable P Q
  change tvDist ((multivariateGaussian (WithLp.toLp 2 u) A).map L)
     ((multivariateGaussian (WithLp.toLp 2 v) B).map L) ≤ tvDist P Q at ht2
  rw [gaussian_coordinate_change e _ _ hA, gaussian_coordinate_change e _ _ hB] at ht2
  have h := (BosonicResources.lemma_A3 _ _ _ _ (hA.submatrix e.symm.injective)
      (hB.submatrix e.symm.injective) ((ht2.trans ht).trans ht')).1.trans (ht2.trans ht)
  have hi : ((B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm) *
      (B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm)).trace =
      (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace := by
    have hsub : A.submatrix e.symm e.symm - B.submatrix e.symm e.symm =
        (A-B).submatrix e.symm e.symm := rfl
    simp only [Matrix.inv_submatrix_equiv, hsub, Matrix.submatrix_mul_equiv,
      Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => (B⁻¹ * (A-B) * B⁻¹ * (A-B)) i i)
  have hz : ((v ∘ e.symm) - (u ∘ e.symm)) = (v-u) ∘ e.symm := rfl
  rw [hi, hz, Matrix.inv_submatrix_equiv, quadratic_reindex] at h
  constructor <;> linarith [le_max_left (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u)))), le_max_right (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))))]

private lemma moments_of_tv {ι : Type} [Fintype ι] [DecidableEq ι]
    (a m : ι → ℝ) (U C : Matrix ι ι ℝ) (hU : U.PosDef) (hC : C.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 a) U)
       (multivariateGaussian (WithLp.toLp 2 m) C) ≤ t) (ht' : t ≤ 1 / 600) :
    GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (a-m)) ≤ 200*t ∧
      frobNorm (GaussEITomo.invSqrt C * U * GaussEITomo.invSqrt C - 1) ≤ 200*t := by
  obtain ⟨hcov,hmean⟩ := gaussian_geometry a m U C hU hC t ht ht'
  let R := CFC.sqrt C
  let T := R⁻¹
  have hR : R * R = C := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have hunit : IsUnit R := by
    apply (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp
    rw [sq,hR]
    exact hC.isUnit
  have hdet := R.isUnit_iff_isUnit_det.mp hunit
  have hT : Tᵀ = T := (CFC.sqrt_nonneg C).posSemidef.inv.isHermitian.eq
  have hTT : T*T = C⁻¹ := by rw [← hR, Matrix.mul_inv_rev]
  have hrtr : T*C*T = 1 := by
    rw [← hR, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul, Matrix.mul_nonsing_inv _ hdet]
  have hn : (m-a) = -(a-m) := by abel
  constructor
  · convert hmean using 1
    unfold GaussEITomo.vnorm2
    congr 1
    change ∑ i, (T *ᵥ (a - m)) i ^ 2 = _
    rw [hn, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, ← hTT, ← mulVec_mulVec,
      dotProduct_mulVec, ← hT, vecMul_transpose, hT]
    simp [dotProduct, sq]
  · let D := U-C
    let X := T*D*T
    have hX : Xᵀ = X := by
      simp only [X,D,transpose_mul,transpose_sub,hT,show Uᵀ = U from hU.isHermitian.eq,
        show Cᵀ = C from hC.isHermitian.eq,Matrix.mul_assoc]
    have hdiff : T*U*T - 1 = X := by dsimp [X,D]; rw [mul_sub,sub_mul,hrtr]
    have hsq : (X*X).trace = (C⁻¹ * D * C⁻¹ * D).trace := by
      calc (X*X).trace = (T * (D*T*T*D) * T).trace := by dsimp [X]; noncomm_ring
           _ = (T*T*(D*T*T*D)).trace := trace_mul_cycle _ _ _
           _ = (C⁻¹ * D * C⁻¹ * D).trace := by rw [hTT]; congr 1; rw [← hTT]; noncomm_ring
    change frobNorm (T*U*T-1) ≤ 200*t
    rw [hdiff]
    convert hcov using 1
    unfold frobNorm
    congr 1
    rw [← hsq]
    simp only [Matrix.trace, diag, Matrix.mul_apply, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij := congrFun (congrFun hX i) j
    change X j i = X i j at hij
    rw [hij, sq]

private lemma relative_moments_in_coordinates {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Fin d ≃ ι) (a : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (m : ι → ℝ) (C : Matrix ι ι ℝ) (hU : U.PosDef) (hC : C.PosDef)
    (t : ℝ) (ht' : t ≤ 1 / 600)
    (ht : tvDist (multivariateGaussian a U)
      (multivariateGaussian (WithLp.toLp 2 (m ∘ b)) (C.submatrix b b)) ≤ t) :
    let ah := a.ofLp ∘ b.symm
    let Uh := U.submatrix b.symm b.symm
    Uh.transpose = Uh ∧
      GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (ah - m)) ≤ 200*t ∧
      frobNorm (GaussEITomo.invSqrt C * Uh * GaussEITomo.invSqrt C - 1) ≤ 200*t := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ b
  have h := (tv_map_contraction L L.continuous.measurable _ _).trans ht
  rw [gaussian_coordinate_change b a U hU,
    gaussian_coordinate_change b _ _ (hC.submatrix b.injective)] at h
  have mback : ((m ∘ b) ∘ b.symm) = m := by funext i; simp
  have cback : (C.submatrix b b).submatrix b.symm b.symm = C := by ext i j; simp
  simp only [mback, cback] at h
  have hu := hU.submatrix b.symm.injective
  exact ⟨hu.isHermitian.eq, moments_of_tv _ _ _ _ hu hC t h ht'⟩



private theorem traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  apply le_iInf
  intro e
  let f : NuclearExpansion (-X) := {
    left := fun k => -e.left k
    right := e.right
    summable := by simpa using e.summable
    coefficients := by
      intro i j
      change -(X i j) = ∑' k, -(e.left k i) * star (e.right k j)
      simp only [e.coefficients i j, neg_mul, tsum_neg] }
  exact (iInf_le _ f).trans (le_of_eq (by simp [f]))

private theorem traceDist_comm' {I : Type} (X Y : Matrix I I ℂ) :
    traceDist X Y = traceDist Y X := by
  have h (A B : Matrix I I ℂ) : traceDist A B ≤ traceDist B A := by
    unfold traceDist
    have h := traceSize_neg_le (B - A)
    rw [neg_sub] at h
    gcongr
  exact le_antisymm (h X Y) (h Y X)


variable {ι : Type} [Fintype ι] [DecidableEq ι]
private lemma trace_product_nonneg {A B : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let R := CFC.sqrt A
  have ht : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have h := (hb.conjTranspose_mul_mul_same R).trace_nonneg
  rw [ht, trace_mul_cycle, show R * R = A from CFC.sqrt_mul_sqrt_self A ha.nonneg] at h
  exact h

private lemma trace_pair_mono {A B D : Matrix ι ι ℝ} (h : A ≤ B) (hd : D.PosSemidef) :
    (A * D).trace ≤ (B * D).trace := by
  have ht := trace_product_nonneg (le_iff.mp h) hd
  rwa [sub_mul, trace_sub, sub_nonneg] at ht


private lemma whitened_sq (C : Matrix ι ι ℝ) (hC : C.PosDef) (d : ι → ℝ) :
    (GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ d))^2 = d ⬝ᵥ (C⁻¹ *ᵥ d) := by
  let R := GaussEITomo.invSqrt C
  have rt : Rᵀ = R := (CFC.sqrt_nonneg C).posSemidef.inv.isHermitian.eq
  have rr : R*R = C⁻¹ := by change (CFC.sqrt C)⁻¹*(CFC.sqrt C)⁻¹=C⁻¹; rw [← Matrix.mul_inv_rev,CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
  have sq : (R *ᵥ d) ⬝ᵥ (R *ᵥ d)=d ⬝ᵥ (C⁻¹ *ᵥ d) := by
    rw [← Matrix.dotProduct_transpose_mulVec,rt,Matrix.mulVec_mulVec,rr,dotProduct_comm]
  rw [← sq]; simp [GaussEITomo.vnorm2,R,dotProduct,pow_two,Finset.sum_nonneg (fun i _ => mul_self_nonneg _)]

private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Mat (n : ℕ) := Matrix (G n) (G n) ℝ
private abbrev Density (n : ℕ) := State (Occupation (Fin n))

private lemma gaussian_mem {n : ℕ} {ρ : Density n} (μ : G n → ℝ) (S : Mat n)
    (h : IsGaussianState ρ μ S) : ρ ∈ OptGaussTomo.boseGauss n := ⟨_,_,h⟩

private lemma fallback (n : ℕ) : ∃ σ : Density n, σ ∈ OptGaussTomo.boseGauss n := by
  let V := (1/2:ℝ) • (1:Mat n)
  obtain ⟨σ,h,_⟩ := pure_covariance_realization V (PosDef.one.smul (by norm_num)) (by
    dsimp only; simp [V,smul_smul] <;> norm_num)
  exact ⟨σ,gaussian_mem _ _ h⟩

private def decoder (n : ℕ) (a : G n → ℝ) (H : Mat n) : Density n := open Classical in
  if h : ∃ σ : Density n, IsGaussianState σ a H then h.choose else (fallback n).choose

private lemma decoder_mem (n : ℕ) (a : G n → ℝ) (H : Mat n) : decoder n a H ∈ OptGaussTomo.boseGauss n := by
  classical
  unfold decoder; split
  next h => exact gaussian_mem a H h.choose_spec
  next h => exact (fallback n).choose_spec

private theorem calibrated_bound {n : ℕ} (hn : 1≤n) (ρ π : Density n) (m a : G n → ℝ) (S W U : Mat n)
    (hπ : IsGaussianState π m S) (hW : W.PosSemidef) (hcal : ((2:ℝ) • S-W).PosSemidef)
    (t : ℝ) (ht : 0 < t) (hsmall : 1400*t ≤ 1/8)
    (htv : traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal t)
    (hu : Uᵀ=U) (hm : GaussEITomo.vnorm2 (GaussEITomo.invSqrt (S+W) *ᵥ (a-m)) ≤ 1400*t)
    (hc : frobNorm (GaussEITomo.invSqrt (S+W) * U * GaussEITomo.invSqrt (S+W) - 1) ≤ 1400*t) :
    traceDist ρ.coefficients (decoder n a ((1/(1-1400*t)) • U-W)).coefficients ≤
      ENNReal.ofReal (60000*(n:ℝ)*t) := by
  classical
  let C := S+W
  let z := 1400*t
  let H := (1/(1-z)) • U-W
  let σ := decoder n a H
  have hz : 0≤z := by dsimp [z]; linarith
  have hS := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1
  have hC : C.PosDef := hS.add_posSemidef hW
  have hCS : ((3:ℝ) • S-C).PosSemidef := by convert hcal using 1; dsimp only [C]; module
  let V := (2:ℝ) • C-1
  have aux : (1/2:ℝ) • (V+1)=C := by dsimp only [V]; module
  have hcov := heterodyne_covariance_inflation V U z (by dsimp [z]; linarith) hu (aux ▸ hC) (by rwa [aux])
  dsimp only at hcov
  have hl : (H-S).PosSemidef := by convert hcov.1.smul (show 0≤(1/2:ℝ) by norm_num) using 1; dsimp only [H,V,C]; module
  let k := 2*z/(1-z)
  have hco : (k • C-(H-S)).PosSemidef := by
    convert hcov.2.smul (show 0≤(1/2:ℝ) by norm_num) using 1; dsimp only [H,V,C,k]; module
  have hk : 0≤k := by dsimp [k,z]; positivity [show (0:ℝ)<1-1400*t by linarith]
  have hk3 : k ≤ 3*z := by apply (div_le_iff₀ (by dsimp [z]; linarith : 0 < 1-z)).mpr; nlinarith only [hz, mul_nonneg hz (show 0 ≤ 1/8-z by dsimp [z]; linarith)]
  have hu' : ((3*k) • S-(H-S)).PosSemidef := by convert hco.add (hCS.smul hk) using 1; module
  have hunit := S.isUnit_iff_isUnit_det.mp hS.isUnit
  have bound := trace_pair_mono (le_iff.mpr hu') hS.inv.posSemidef
  rw [trace_mul_comm (H-S) S⁻¹,Matrix.smul_mul,mul_nonsing_inv _ hunit,trace_smul,trace_one,smul_eq_mul] at bound
  have cardG : (Fintype.card (G n):ℝ)=2*(n:ℝ) := by simp [G]; ring
  rw [cardG] at bound
  have hcov_bd : 2*(S⁻¹*(H-S)).trace ≤ 36*(n:ℝ)*z := by
    nlinarith only [bound,mul_le_mul_of_nonneg_left hk3 (show 0≤(n:ℝ) by positivity)]
  obtain ⟨τ,hτ⟩ := gaussianState_exists_of_le π m S hπ a H hl
  have hσ : IsGaussianState σ a H := by
    have he : ∃ τ : Density n, IsGaussianState τ a H := ⟨τ,hτ⟩
    simp only [σ,decoder,dif_pos he]; exact he.choose_spec
  have hm2 : (a-m) ⬝ᵥ (C⁻¹ *ᵥ (a-m)) ≤ z^2 := by
    rw [← whitened_sq C hC]; exact (sq_le_sq₀ (Real.sqrt_nonneg _) hz).mpr hm
  have him := loewner_inv_form_le C S hC hS 3 (by norm_num) hCS (a-m)
  have hm_bd : Real.sqrt ((a-m) ⬝ᵥ (S⁻¹ *ᵥ (a-m))) / Real.sqrt 2 ≤ 2*z := by
    have h : Real.sqrt ((a-m) ⬝ᵥ (S⁻¹ *ᵥ (a-m))) ≤ 2*z := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [him,hm2,sq_nonneg z]⟩
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).mpr
    exact h.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]))
  have hp := gaussian_ordered_perturbation π σ m a S H hπ hσ hl
  rw [traceDist_comm'] at hp
  have b := (traceDist_triangle ρ.coefficients π.coefficients σ.coefficients).trans (add_le_add htv
    (hp.trans (add_le_add (ENNReal.ofReal_le_ofReal hcov_bd) (ENNReal.ofReal_le_ofReal hm_bd))))
  rw [← ENNReal.ofReal_add (by positivity : 0≤36*(n:ℝ)*z) (by positivity : 0≤2*z),← ENNReal.ofReal_add ht.le (by positivity)] at b
  have nt := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn) ht.le
  exact b.trans (ENNReal.ofReal_le_ofReal (by dsimp only [z]; nlinarith only [nt,ht.le]))

/-- The final robust batch once the selected Gaussian probe covariance is at most twice
that of the reference. The decoder takes the probe covariance and the fresh outcomes;
it returns a physical Gaussian state even outside the success event. -/
theorem _root_.solution (n : ℕ) (hn : 1≤n)
    (δ t : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (ht : 0<t) (ht1 : t≤1/20000) :
    ∃ (B : ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/t)/t^2 ∧
      (∀ W x, est W x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal t →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W x).coefficients ≤ ENNReal.ofReal (60000*(n:ℝ)*t) := by
  classical
  obtain ⟨B,a,U,cost,_,_,hU,stat⟩ := robust_gaussian_parameter_estimation (n+n) (by omega) δ t hδ hδ1 ht (by linarith)
  let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (x : Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := fun i => L (x i)
  have hf : Measurable f := measurable_pi_lambda _ fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  let ah (x : Fin B → EuclideanSpace ℝ (G n)) := (a (f x)).ofLp ∘ e
  let Uh (x : Fin B → EuclideanSpace ℝ (G n)) := (U (f x)).submatrix e e
  refine ⟨B,fun W x => decoder n (ah x) ((1/(1-1400*t)) • Uh x-W),cost,fun _ _ => decoder_mem n _ _,?_⟩
  intro W P ρ π m S hP hπ hcal hcl
  let law := P.law ρ.coefficients
  let _ : IsProbabilityMeasure law := P.law_prob _ ρ.density
  let _ : IsProbabilityMeasure (P.law π.coefficients) := P.law_prob _ π.density
  let _ : IsProbabilityMeasure (law.map L) := Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let sample : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))) := ⟨law.map L, inferInstance⟩
  obtain ⟨E,mE,mass,good⟩ := stat sample
  have hs := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1
  have hgp := hP.choose_spec.1 (0 : EuclideanSpace ℝ (G n))
  have hW := (gaussian_overlap _ _ _ _ _ _ hgp hgp).1
  have hC := hs.add hW
  have coordinateLaw : (P.law π.coefficients).map L =
      multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm)) ((S+W).submatrix e.symm e.symm) := by
    rw [gaussian_measurement_law P W hP π m S hπ,gaussian_coordinate_change e _ _ hC]
  have htv : tvDist (sample : Measure _) (multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm))
      ((S+W).submatrix e.symm e.symm)) ≤ t := by
    rw [← coordinateLaw]
    apply (tv_map_contraction L L.continuous.measurable law (P.law π.coefficients)).trans
    exact (ENNReal.ofReal_le_ofReal_iff ht.le).mp ((fockPOVM_tv_le_traceDist P ρ π).trans hcl)
  refine ⟨f ⁻¹' E,hf mE,?_,?_⟩
  · rw [← Measure.map_apply hf mE]
    change ENNReal.ofReal (1-δ) ≤ ((Measure.pi fun _ : Fin B => law).map f) E
    rw [Measure.pi_map_pi (f:=fun _ : Fin B => L) (fun _ => L.continuous.measurable.aemeasurable)]
    exact mass
  · intro x hx
    have h := good (f x) hx _ _ (hC.submatrix e.symm.injective) htv
    have he := relative_moments_in_coordinates e.symm _ _ m (S+W) (hU (f x)) hC (7*t) (by linarith) h
    apply calibrated_bound hn ρ π m (ah x) S W (Uh x) hπ hW.posSemidef hcal t ht (by linarith) hcl he.1
    · simpa only [ah,Equiv.symm_symm,←mul_assoc,show (200:ℝ)*7=1400 by norm_num] using he.2.1
    · simpa only [Uh,Equiv.symm_symm,←mul_assoc,show (200:ℝ)*7=1400 by norm_num] using he.2.2
end
end AgnGaussTomo.CalibratedFinish
