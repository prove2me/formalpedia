-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P23.log_schatten_convex
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:26:57.795419+00:00
-- url     : https://prove2.me/submissions/5f077c8c-31bc-4714-8317-1d7e035fc35f

import Definitions.hex_ec.hex_84.Def_QAlgorithms_Papers_Independent_Next46_P23
import Theorems.hex_38.hex_85.Thm_QuantumLinearAlgebra_sorted_svd_of_finrank_le

noncomputable section

open Matrix Unitary Set
open scoped BigOperators ENNReal Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P50 (schattenNorm)
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)

namespace LogSchattenConvex

open Complex.HadamardThreeLines

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma unitary_svd (X : Mat I) :
    ∃ (U V : Matrix.unitaryGroup I ℂ) (s : I → ℝ),
      (∀ i, 0 ≤ s i) ∧ X = (U : Mat I) * diagonal (fun i => (s i : ℂ)) * star (V : Mat I) := by
  obtain ⟨b, c, s, hs, _, hX⟩ :=
    QuantumLinearAlgebra.sorted_svd_of_finrank_le (toEuclideanLin X) le_rfl
  let e : I ≃ Fin (Module.finrank ℂ (EuclideanSpace ℂ I)) :=
    Fintype.equivFinOfCardEq (finrank_euclideanSpace (ι := I) (𝕜 := ℂ)).symm
  let std := EuclideanSpace.basisFun I ℂ
  let U : Matrix.unitaryGroup I ℂ :=
    ⟨std.toBasis.toMatrix (c.reindex e.symm).toBasis,
      std.toMatrix_orthonormalBasis_mem_unitary (c.reindex e.symm)⟩
  let V : Matrix.unitaryGroup I ℂ :=
    ⟨std.toBasis.toMatrix (b.reindex e.symm).toBasis,
      std.toMatrix_orthonormalBasis_mem_unitary (b.reindex e.symm)⟩
  refine ⟨U, V, s ∘ e, fun i => hs (e i), ?_⟩
  have heq : X * (V : Mat I) = (U : Mat I) * diagonal (fun i => (s (e i) : ℂ)) := by
    apply Matrix.ext
    intro i j
    rw [mul_diagonal, mul_apply]
    have hj := congrArg (fun v : EuclideanSpace ℂ I => v.ofLp i) (hX (e j))
    simpa [U, V, std, Matrix.mul_apply, Matrix.mul_diagonal, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_repr,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hj
  have hcancel := congrArg (fun Y : Mat I => Y * star (V : Mat I)) heq
  simpa only [Function.comp_apply, mul_assoc, ← Unitary.coe_star, coe_mul_star_self, mul_one] using hcancel

private def diagAlg : (I → ℂ) →⋆ₐ[ℂ] Mat I :=
  { diagonalAlgHom (n := I) (α := ℂ) ℂ with
    map_star' := fun d => (diagonal_conjTranspose d).symm }

private lemma cfc_diag_real (f : ℝ → ℝ) (r : I → ℝ) :
    cfc f (diagonal fun i => (r i : ℂ)) = diagonal (fun i => (f (r i) : ℂ)) := by
  let ψ : (I → ℂ) →⋆ₐ[ℂ] Mat I := diagAlg
  let d : I → ℂ := fun i => r i
  have hd : IsSelfAdjoint d := by ext i; simp [d, Pi.star_apply]
  let g : ℂ → ℂ := fun z => f z.re
  have hcont : ContinuousOn g (⋃ i, spectrum ℂ (d i)) := by
    refine ((Set.finite_range d).continuousOn g).mono ?_
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hsub : spectrum ℂ (d i) ⊆ {d i} := CFC.spectrum_algebraMap_subset (d i)
    exact ⟨i, (Set.mem_singleton_iff.mp (hsub hi)).symm⟩
  have hψ : Continuous ψ := ψ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  change cfc f (ψ d) = ψ (fun i => (f (r i) : ℂ))
  rw [cfc_real_eq_complex f (hd.map ψ)]
  change cfc g (ψ d) = _
  rw [← ψ.map_cfc g d (by rwa [Pi.spectrum_eq]) hψ hd.isStarNormal (hd.map ψ).isStarNormal]
  congr 1
  rw [cfc_map_pi (S := ℂ) g d hcont hd.isStarNormal (fun i => by infer_instance)]
  ext i
  simpa [g, d] using cfc_algebraMap (A := ℂ) (d i) g

/-- The finite Schatten norm as the ℓp norm of the singular values. -/
private lemma schatten_factor {p : ℝ} (hp : 0 < p) (U V : Matrix.unitaryGroup I ℂ)
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    schattenNorm (ENNReal.ofReal p)
      ((U : Mat I) * diagonal (fun i => (s i : ℂ)) * star (V : Mat I)) =
      (∑ i, s i ^ p) ^ (1 / p) := by
  let D : Mat I := diagonal (fun i => (s i : ℂ))
  let R : Mat I := diagonal (fun i => ((s i ^ (2 : ℕ) : ℝ) : ℂ))
  let X : Mat I := (U : Mat I) * D * star (V : Mat I)
  have hD : star D = D := by simp [D, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
  have hDD : D * D = R := by simp [D, R, diagonal_mul_diagonal, pow_two]
  let φ := Unitary.conjStarAlgAut ℂ (Mat I) V
  have hGram : Xᴴ * X = φ R := by
    change star X * X = φ R
    simp only [X, φ, star_mul, star_star, conjStarAlgAut_apply, hD]
    calc
      _ = (V : Mat I) * (D * D) * star (V : Mat I) := by
        simp only [mul_assoc, ← mul_assoc (star (U : Mat I)) (U : Mat I), coe_star_mul_self, one_mul]
      _ = _ := by rw [hDD]
  let f : ℝ → ℝ := fun t => t ^ (p / 2)
  have hR : IsSelfAdjoint R := by
    change star R = R
    simp [R, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def]
  have hφ : Continuous φ := φ.toStarAlgHom.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcf := φ.toStarAlgHom.map_cfc f R
    ((R.finite_real_spectrum).continuousOn f) hφ hR (hR.map φ.toStarAlgHom)
  unfold schattenNorm
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  change ((cfc f (Xᴴ * X)).trace.re) ^ (1 / p) = _
  rw [hGram]
  change ((cfc f (φ.toStarAlgHom R)).trace.re) ^ (1 / p) = _
  rw [← hcf]
  change (((V : Mat I) * cfc f R * star (V : Mat I)).trace.re) ^ (1 / p) = _
  rw [Matrix.trace_mul_comm, ← mul_assoc, coe_star_mul_self, one_mul]
  rw [show cfc f R = diagonal (fun i => (f (s i ^ (2 : ℕ)) : ℂ)) from
    cfc_diag_real f (fun i => s i ^ (2 : ℕ)), trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re, f]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hs i)]
  congr 1
  ring

private lemma sum_norm_row_sq (U : Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ j, ‖(U : Mat I) i j‖ ^ 2 = 1 := by
  have h := congrArg (fun X : Mat I => (X i i).re) (Unitary.coe_mul_star_self U)
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, Complex.re_sum,
    Complex.mul_conj, Complex.sq_norm] using h

private lemma sum_norm_col_sq (U : Matrix.unitaryGroup I ℂ) (j : I) :
    ∑ i, ‖(U : Mat I) i j‖ ^ 2 = 1 := by
  simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose] using sum_norm_row_sq (star U) j

/-- Taking the ordinary diagonal is contractive from the Schatten norm to ℓp.
The weights are averages of squared row and column entries of the two unitaries. -/
private lemma diag_pow_le {p : ℝ} (hp : 1 ≤ p) (U V : Matrix.unitaryGroup I ℂ)
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i, ‖((U : Mat I) * diagonal (fun j => (s j : ℂ)) * (V : Mat I)) i i‖ ^ p ≤
      ∑ j, s j ^ p := by
  let w : I → I → ℝ := fun i j => (‖(U : Mat I) i j‖ ^ 2 + ‖(V : Mat I) j i‖ ^ 2) / 2
  have hw (i j : I) : 0 ≤ w i j := by dsimp [w]; positivity
  have hwrow (i : I) : ∑ j, w i j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_row_sq, sum_norm_col_sq]
    norm_num
  have hwcol (j : I) : ∑ i, w i j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_col_sq, sum_norm_row_sq]
    norm_num
  calc
    _ ≤ ∑ i, ∑ j, w i j * s j ^ p := by
      apply Finset.sum_le_sum
      intro i _
      have hdiag : ‖((U : Mat I) * diagonal (fun j => (s j : ℂ)) * (V : Mat I)) i i‖ ≤
          ∑ j, w i j * s j := by
        rw [mul_apply]
        simp only [mul_diagonal]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs j)]
        rw [mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hs j)
        dsimp [w]
        nlinarith [sq_nonneg (‖(U : Mat I) i j‖ - ‖(V : Mat I) j i‖)]
      refine (Real.rpow_le_rpow (norm_nonneg _) hdiag (zero_le_one.trans hp)).trans ?_
      simpa only [smul_eq_mul] using (convexOn_rpow hp).map_sum_le
        (t := Finset.univ) (w := w i) (p := s) (fun j _ => hw i j) (hwrow i) (fun j _ => hs j)
    _ = _ := by rw [Finset.sum_comm]; simp [← Finset.sum_mul, hwcol]

private lemma diagLp_bound {p : ℝ} (hp : 1 ≤ p) (X : Mat I) :
    ‖WithLp.toLp (ENNReal.ofReal p) (fun i => X i i)‖ ≤ schattenNorm (ENNReal.ofReal p) X := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨U, V, s, hs, hX⟩ := unitary_svd X
  rw [PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hp'.le] using hp'), ENNReal.toReal_ofReal hp'.le, hX,
    schatten_factor hp' U V s hs]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact diag_pow_le hp U (star V) s hs

private lemma schatten_unitary {p : ℝ} (hp : 0 < p) (U V : Matrix.unitaryGroup I ℂ)
    (X : Mat I) :
    schattenNorm (ENNReal.ofReal p) ((U : Mat I) * X * (V : Mat I)) =
      schattenNorm (ENNReal.ofReal p) X := by
  obtain ⟨L, R, s, hs, hX⟩ := unitary_svd X
  rw [hX, schatten_factor hp L R s hs]
  simpa only [Submonoid.coe_mul, star_mul, star_star, Unitary.coe_star, mul_assoc] using
    schatten_factor hp (U * L) (star V * R) s hs

/-- Scalar complex power with zero on the kernel, at every exponent. -/
private def supportExp (r : ℝ) (z : ℂ) : ℂ :=
  if r = 0 then 0 else Complex.exp ((Real.log r : ℂ) * z)

private lemma supportExp_real {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    supportExp r t = ↑(if r = 0 then 0 else r ^ t) := by
  by_cases h : r = 0
  · simp [supportExp, h]
  rw [supportExp, if_neg h, if_neg h, Real.rpow_def_of_pos (lt_of_le_of_ne hr (Ne.symm h)),
    Complex.ofReal_exp, Complex.ofReal_mul]

private def spectralAlg {A : Mat I} (hA : A.IsHermitian) : (I → ℂ) →⋆ₐ[ℂ] Mat I :=
  (Unitary.conjStarAlgAut ℂ (Mat I) hA.eigenvectorUnitary).toStarAlgHom.comp diagAlg

private def spectralExp {A : Mat I} (hA : A.IsHermitian) (z : ℂ) : Mat I :=
  spectralAlg hA (fun i => supportExp (hA.eigenvalues i) z)

private lemma spectralExp_real {A : Mat I} (hA : A.PosSemidef) (t : ℝ) :
    spectralExp hA.isHermitian t = supportPower A t := by
  unfold spectralExp supportPower
  rw [hA.isHermitian.cfc_eq]
  change spectralAlg hA.isHermitian _ = spectralAlg hA.isHermitian _
  exact congrArg (spectralAlg hA.isHermitian)
    (funext fun i => supportExp_real (hA.eigenvalues_nonneg i) t)

private lemma differentiable_spectralExp {A : Mat I} (hA : A.IsHermitian) :
    Differentiable ℂ (spectralExp hA) := by
  let T := (spectralAlg hA).toAlgHom.toLinearMap.toContinuousLinearMap
  change Differentiable ℂ (fun z => T (fun i => supportExp (hA.eigenvalues i) z))
  apply T.differentiable.comp
  apply differentiable_pi.mpr
  intro i
  by_cases hi : hA.eigenvalues i = 0
  · simp [supportExp, hi, differentiable_const]
  simp only [supportExp, if_neg hi]
  fun_prop

/-- The imaginary part of the exponent acts by a unitary. The value used for the phase
on a zero eigenspace is immaterial because the supported power there is always zero. -/
private lemma spectralExp_split {A : Mat I} (hA : A.IsHermitian) (z : ℂ) :
    ∃ U : Matrix.unitaryGroup I ℂ,
      spectralExp hA z = (U : Mat I) * spectralExp hA (z.re : ℂ) ∧
      spectralExp hA z = spectralExp hA (z.re : ℂ) * (U : Mat I) := by
  let v : I → ℂ := fun i => Complex.exp
    (((Real.log (hA.eigenvalues i) * z.im : ℝ) : ℂ) * Complex.I)
  have hv (i : I) : ‖v i‖ = 1 := by simp [v, Complex.norm_exp]
  have hv' (i : I) : star (v i) * v i = 1 := by
    rw [mul_comm]
    change v i * conj (v i) = 1
    rw [Complex.mul_conj, ← Complex.sq_norm, hv, one_pow, Complex.ofReal_one]
  have hvunit : v ∈ unitary (I → ℂ) := by
    rw [Unitary.mem_iff]
    constructor <;> ext i
    · exact hv' i
    · simpa only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, mul_comm (v i)] using hv' i
  have hU : spectralAlg hA v ∈ unitary (Mat I) := by
    rw [Unitary.mem_iff] at hvunit ⊢
    constructor
    · rw [← map_star, ← map_mul, hvunit.1, map_one]
    · rw [← map_star, ← map_mul, hvunit.2, map_one]
  let U : Matrix.unitaryGroup I ℂ := ⟨spectralAlg hA v, hU⟩
  have hscalar (i : I) :
      supportExp (hA.eigenvalues i) z = v i * supportExp (hA.eigenvalues i) (z.re : ℂ) := by
    by_cases hz : hA.eigenvalues i = 0
    · simp [supportExp, hz]
    simp only [supportExp, if_neg hz, v, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  refine ⟨U, ?_, ?_⟩
  · change spectralAlg hA _ = spectralAlg hA v * spectralAlg hA _
    rw [← map_mul]
    exact congrArg (spectralAlg hA) (funext hscalar)
  · change spectralAlg hA _ = spectralAlg hA _ * spectralAlg hA v
    rw [← map_mul, mul_comm _ v]
    exact congrArg (spectralAlg hA) (funext hscalar)

set_option maxHeartbeats 900000 in
private lemma three_lines_product (A B : Mat I) (hA : A.PosSemidef) (hB : B.PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) (a b u : ℝ) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    let N : ℝ → ℝ := fun t => schattenNorm (ENNReal.ofReal p)
      (supportPower A t * supportPower B (1 - t))
    N (u * a + (1 - u) * b) ≤ N a ^ u * N b ^ (1 - u) := by
  let q := ENNReal.ofReal p
  have hp' : 0 < p := zero_lt_one.trans_le hp
  let : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let X (t : ℝ) : Mat I := supportPower A t * supportPower B (1 - t)
  let w (z : ℂ) : ℂ := z * (a : ℂ) + (1 - z) * (b : ℂ)
  let G (z : ℂ) : Mat I := spectralExp hA.isHermitian (w z) * spectralExp hB.isHermitian (1 - w z)
  change schattenNorm q (X (u * a + (1 - u) * b)) ≤
    schattenNorm q (X a) ^ u * schattenNorm q (X b) ^ (1 - u)
  have hw : Differentiable ℂ w := by dsimp only [w]; fun_prop
  have hwb : Differentiable ℂ (fun z => 1 - w z) := (differentiable_const (1 : ℂ)).sub hw
  have hG : Differentiable ℂ G :=
    ((differentiable_spectralExp hA.isHermitian).comp hw).mul
      ((differentiable_spectralExp hB.isHermitian).comp hwb)
  have hreal (t : ℝ) : G t = X (t * a + (1 - t) * b) := by
    have hwreal : w (t : ℂ) = ((t * a + (1 - t) * b : ℝ) : ℂ) := by push_cast; rfl
    have hwreal' : 1 - w (t : ℂ) = ((1 - (t * a + (1 - t) * b) : ℝ) : ℂ) := by
      rw [hwreal]
      push_cast
      rfl
    change spectralExp hA.isHermitian (w ↑t) * spectralExp hB.isHermitian (1 - w ↑t) = _
    rw [hwreal', hwreal, spectralExp_real hA, spectralExp_real hB]
  have hunit (z : ℂ) : ∃ L R : Matrix.unitaryGroup I ℂ,
      G z = (L : Mat I) * G (z.re : ℂ) * (R : Mat I) := by
    obtain ⟨L, hL, _⟩ := spectralExp_split hA.isHermitian (w z)
    obtain ⟨R, _, hR⟩ := spectralExp_split hB.isHermitian (1 - w z)
    have hre : ((w z).re : ℂ) = w (z.re : ℂ) := by
      simp [w, Complex.mul_re, Complex.add_re, Complex.sub_re]
    have hre' : (((1 - w z).re : ℝ) : ℂ) = 1 - w (z.re : ℂ) := by
      rw [Complex.sub_re, Complex.one_re, Complex.ofReal_sub, Complex.ofReal_one, hre]
    refine ⟨L, R, ?_⟩
    simp only [G, hL, hR, hre, hre', mul_assoc]
  obtain ⟨U, V, s, hs, hS⟩ := unitary_svd (G (u : ℂ))
  let P : Mat I →L[ℂ] PiLp q (fun _ : I => ℂ) :=
    (PiLp.continuousLinearEquiv q ℂ (fun _ : I => ℂ)).symm.toContinuousLinearMap.comp
      (Matrix.diagLinearMap I ℂ ℂ).toContinuousLinearMap
  let f (z : ℂ) := P (star (U : Mat I) * G z * (V : Mat I))
  have hP (M : Mat I) : P M = WithLp.toLp q (fun i => M i i) := rfl
  have hf : Differentiable ℂ f := P.differentiable.comp
    (((differentiable_const (star (U : Mat I))).mul hG).mul (differentiable_const (V : Mat I)))
  have hbase (z : ℂ) : ‖f z‖ ≤ schattenNorm q (G (z.re : ℂ)) := by
    obtain ⟨L, R, hEq⟩ := hunit z
    calc
      ‖f z‖ ≤ schattenNorm q (star (U : Mat I) * G z * (V : Mat I)) := by
        change ‖P (star (U : Mat I) * G z * (V : Mat I))‖ ≤ _
        rw [hP]
        exact diagLp_bound hp _
      _ = schattenNorm q (G z) := schatten_unitary hp' (star U) V _
      _ = schattenNorm q (G (z.re : ℂ)) := by rw [hEq, schatten_unitary hp']
  have hBdd : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    have hc : Continuous (fun t : ℝ => ‖G (t : ℂ)‖) :=
      (hG.continuous.comp Complex.continuous_ofReal).norm
    obtain ⟨M, hM⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).bddAbove_image hc.continuousOn
    refine ⟨‖P‖ * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Icc (0 : ℝ) 1 := hz
    obtain ⟨L, R, hEq⟩ := hunit z
    calc
      ‖f z‖ ≤ ‖P‖ * ‖star (U : Mat I) * G z * (V : Mat I)‖ := P.le_opNorm _
      _ = ‖P‖ * ‖G (z.re : ℂ)‖ := by
        simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul, hEq]
      _ ≤ ‖P‖ * M := mul_le_mul_of_nonneg_left (hM ⟨_, hz', rfl⟩) (norm_nonneg _)
  have hleft (z : ℂ) (hz : z.re ∈ ({0} : Set ℝ)) : ‖f z‖ ≤ schattenNorm q (X b) := by
    have hz' : z.re = 0 := hz
    have hzG : G (z.re : ℂ) = X b := by
      rw [hreal, hz', zero_mul, zero_add, sub_zero, one_mul]
    exact hzG ▸ hbase z
  have hright (z : ℂ) (hz : z.re ∈ ({1} : Set ℝ)) : ‖f z‖ ≤ schattenNorm q (X a) := by
    have hz' : z.re = 1 := hz
    have hzG : G (z.re : ℂ) = X a := by
      rw [hreal, hz', one_mul, sub_self, zero_mul, add_zero]
    exact hzG ▸ hbase z
  have hmid : ‖f (u : ℂ)‖ = schattenNorm q (G (u : ℂ)) := by
    have hdiag : star (U : Mat I) * G (u : ℂ) * (V : Mat I) = diagonal (fun i => (s i : ℂ)) := by
      rw [hS]
      calc
        _ = (star (U : Mat I) * (U : Mat I)) * diagonal (fun i => (s i : ℂ)) *
            (star (V : Mat I) * (V : Mat I)) := by simp only [mul_assoc]
        _ = _ := by rw [coe_star_mul_self, coe_star_mul_self, one_mul, mul_one]
    change ‖P (star (U : Mat I) * G (u : ℂ) * (V : Mat I))‖ = _
    have hpr : q.toReal = p := ENNReal.toReal_ofReal hp'.le
    rw [hdiag, hP, PiLp.norm_eq_sum (show 0 < q.toReal from hpr.symm ▸ hp'), hpr]
    rw [hS, schatten_factor hp' U V s hs]
    have hnorm (i : I) : ‖(s i : ℂ)‖ = s i := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs i)]
    simp only [diagonal_apply_eq, hnorm]
  have hu : (u : ℂ) ∈ verticalClosedStrip 0 1 := by
    change (u : ℂ).re ∈ Icc (0 : ℝ) 1
    simpa using (show u ∈ Icc (0 : ℝ) 1 from ⟨hu₀, hu₁⟩)
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hu hf.diffContOnCl hBdd hleft hright
  simpa only [hmid, hreal, Complex.ofReal_re, mul_comm (schattenNorm q (X b) ^ (1 - u))] using h

private lemma schatten_nonneg {p : ℝ} (hp : 0 < p) (X : Mat I) :
    0 ≤ schattenNorm (ENNReal.ofReal p) X := by
  obtain ⟨U, V, s, hs, hX⟩ := unitary_svd X
  rw [hX, schatten_factor hp U V s hs]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hs i) p) _

private lemma log_rpow_affine {p u x y z : ℝ} (hp : 0 < p) (hu : 0 < u) (hu' : u < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : z ≤ x ^ u * y ^ (1 - u)) :
    (ENNReal.ofReal (z ^ p)).log ≤
      (u : EReal) * (ENNReal.ofReal (x ^ p)).log +
        ((1 - u : ℝ) : EReal) * (ENNReal.ofReal (y ^ p)).log := by
  have hv : 0 < 1 - u := sub_pos.mpr hu'
  by_cases hz0 : z = 0
  · simp [hz0, Real.zero_rpow hp.ne']
  have hzp : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  have hxp : 0 < x := by
    by_contra! hnx
    have hx0 : x = 0 := le_antisymm hnx hx
    rw [hx0, Real.zero_rpow hu.ne', zero_mul] at h
    exact hzp.not_ge h
  have hyp : 0 < y := by
    by_contra! hny
    have hy0 : y = 0 := le_antisymm hny hy
    rw [hy0, Real.zero_rpow hv.ne', mul_zero] at h
    exact hzp.not_ge h
  have logPow (r : ℝ) (hr : 0 < r) :
      (ENNReal.ofReal (r ^ p)).log = ((p * Real.log r : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal, if_neg (not_le_of_gt (Real.rpow_pos_of_pos hr _)), Real.log_rpow hr]
  rw [logPow z hzp, logPow x hxp, logPow y hyp, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlog := Real.log_le_log hzp h
  rw [Real.log_mul (Real.rpow_pos_of_pos hxp _).ne' (Real.rpow_pos_of_pos hyp _).ne',
    Real.log_rpow hxp, Real.log_rpow hyp] at hlog
  calc
    _ ≤ p * (u * Real.log x + (1 - u) * Real.log y) := mul_le_mul_of_nonneg_left hlog hp.le
    _ = _ := by ring

end LogSchattenConvex

open LogSchattenConvex

theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A B : Mat I) (hA : A.PosSemidef) (hB : B.PosSemidef) (p : ℝ) (hp : 1 ≤ p) :
    let F : ℝ → EReal := fun a => ENNReal.log (ENNReal.ofReal
      ((schattenNorm (ENNReal.ofReal p) (supportPower A a * supportPower B (1 - a))) ^ p))
    ∀ a b u : ℝ, 0 ≤ u → u ≤ 1 →
      F (u * a + (1 - u) * b) ≤ (u : EReal) * F a + ((1-u : ℝ) : EReal) * F b := by
  intro F a b u hu₀ hu₁
  rcases eq_or_lt_of_le hu₀ with rfl | hu
  · simp
  rcases eq_or_lt_of_le hu₁ with rfl | hv
  · simp
  have hp' : 0 < p := zero_lt_one.trans_le hp
  exact log_rpow_affine hp' hu hv (schatten_nonneg hp' _) (schatten_nonneg hp' _)
    (schatten_nonneg hp' _) (three_lines_product A B hA hB hp a b u hu₀ hu₁)
