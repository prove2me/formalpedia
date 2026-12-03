-- Prove2me | solution 1 for WassInvCov.Shrinkage.pd_case_optimal_in_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:36.002161+00:00
-- url     : https://prove2.me/submissions/8bef263b-be78-404f-bbf2-2b1f73a31a04

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators RealInnerProductSpace

namespace WassShrinkageProof

noncomputable def diagInBasis {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p))
    (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ i, d i • Matrix.vecMulVec (v i).ofLp (v i).ofLp

end WassShrinkageProof

open scoped BigOperators
open WassInvCov.Shrinkage

namespace WassShrinkageProof

noncomputable def scalarPart (t : ℝ) : ℝ := (Real.sqrt (t ^ 2 + 4 * t) - t) / 2

lemma scalarPart_properties {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ scalarPart t ∧ scalarPart t < 1 ∧
      (scalarPart t) ^ 2 = t * (1 - scalarPart t) := by
  have hrad : 0 ≤ t ^ 2 + 4 * t := by positivity
  have hs := Real.sq_sqrt hrad
  have hn := Real.sqrt_nonneg (t ^ 2 + 4 * t)
  dsimp [scalarPart]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

lemma scalarPart_mono : MonotoneOn scalarPart (Set.Ici 0) := by
  intro t ht u hu htu
  obtain ⟨ht0, ht1, hte⟩ := scalarPart_properties ht
  obtain ⟨hu0, hu1, hue⟩ := scalarPart_properties hu
  by_contra h
  have hlt : scalarPart u < scalarPart t := lt_of_not_ge h
  have hmul : t * (1 - scalarPart t) ≤ u * (1 - scalarPart u) :=
    mul_le_mul htu (by linarith) (by linarith) hu
  nlinarith

lemma scalarPart_zero_iff {t : ℝ} (ht : 0 ≤ t) : scalarPart t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have := (scalarPart_properties ht).2.2
    simpa [h] using this.symm
  · rintro rfl
    simp [scalarPart]

lemma phi_eq {p : ℕ} (ρ : ℝ) (lam : Fin p → ℝ) (γ : ℝ) :
    phi16b ρ lam γ = ρ ^ 2 * γ + (∑ i, scalarPart (lam i * γ)) - p := by
  have hf (i : Fin p) : scalarPart (lam i * γ) =
      (Real.sqrt (lam i ^ 2 * γ ^ 2 + 4 * lam i * γ) - lam i * γ) / 2 := by
    unfold scalarPart
    congr 3
    ring
  simp_rw [hf]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold phi16b
  ring

lemma phi_strict {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {lam : Fin p → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : StrictMonoOn (phi16b ρ lam) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [phi_eq, phi_eq]
  have hs : (∑ i, scalarPart (lam i * a)) ≤ ∑ i, scalarPart (lam i * b) := by
    apply Finset.sum_le_sum
    intro i _
    exact scalarPart_mono (mul_nonneg (hlam i) ha) (mul_nonneg (hlam i) hb)
      (mul_le_mul_of_nonneg_left hab.le (hlam i))
  have hm : ρ ^ 2 * a < ρ ^ 2 * b := mul_lt_mul_of_pos_left hab (sq_pos_of_pos hρ)
  linarith

lemma unique_positive_root {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ : 0 < ρ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    ∃! γ : ℝ, 0 < γ ∧ phi16b ρ lam γ = 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hb : 0 ≤ (p : ℝ) / ρ ^ 2 := le_of_lt (div_pos hp' hr)
  have hc : Continuous (phi16b ρ lam) := by unfold phi16b; fun_prop
  have hzero : phi16b ρ lam 0 = -(p : ℝ) := by simp [phi16b]
  have hupper : 0 ≤ phi16b ρ lam ((p : ℝ) / ρ ^ 2) := by
    rw [phi_eq, mul_div_cancel₀ _ (ne_of_gt hr)]
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      (scalarPart_properties (mul_nonneg (hlam i) hb)).1)
    linarith
  obtain ⟨γ, hγ, heq⟩ := intermediate_value_Icc hb hc.continuousOn
    (show 0 ∈ Set.Icc (phi16b ρ lam 0) (phi16b ρ lam ((p : ℝ) / ρ ^ 2)) from
      ⟨by rw [hzero]; linarith, hupper⟩)
  have hgpos : 0 < γ := by
    by_contra h
    have : γ = 0 := le_antisymm (le_of_not_gt h) hγ.1
    subst γ
    rw [hzero] at heq
    linarith
  refine ⟨γ, ⟨hgpos, heq⟩, ?_⟩
  intro y hy
  exact (phi_strict hρ hlam).injOn hy.1.le hgpos.le (hy.2.trans heq.symm)

lemma x_eq {p : ℕ} (lam : Fin p → ℝ) (γ : ℝ) (i : Fin p) :
    x16a lam γ i = γ * (1 - scalarPart (lam i * γ)) := by
  simp only [x16a, scalarPart, mul_pow]
  congr 2
  ring

lemma x_pos {p : ℕ} {lam : Fin p → ℝ} {γ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hγ : 0 < γ) (i : Fin p) : 0 < x16a lam γ i := by
  rw [x_eq]
  exact mul_pos hγ (sub_pos.mpr (scalarPart_properties (mul_nonneg (hlam i) hγ.le)).2.1)

lemma x_le_gamma {p : ℕ} {lam : Fin p → ℝ} {γ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hγ : 0 < γ) (i : Fin p) : x16a lam γ i ≤ γ := by
  rw [x_eq]
  have := (scalarPart_properties (mul_nonneg (hlam i) hγ.le)).1
  nlinarith

lemma x_eq_gamma_iff {p : ℕ} {lam : Fin p → ℝ} {γ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hγ : 0 < γ) (i : Fin p) :
    x16a lam γ i = γ ↔ lam i = 0 := by
  rw [x_eq]
  have hz := scalarPart_zero_iff (mul_nonneg (hlam i) hγ.le)
  constructor
  · intro h
    have : scalarPart (lam i * γ) = 0 := by nlinarith
    have := hz.mp this
    exact (mul_eq_zero.mp this).resolve_right hγ.ne'
  · intro h
    simp [h, scalarPart]

lemma x_identity {p : ℕ} {lam : Fin p → ℝ} {γ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hγ : 0 < γ) (i : Fin p) :
    γ ^ 2 * x16a lam γ i * lam i = (γ - x16a lam γ i) ^ 2 := by
  have h := (scalarPart_properties (mul_nonneg (hlam i) hγ.le)).2.2
  rw [x_eq]
  nlinarith [congrArg (fun z : ℝ => γ ^ 2 * z) h]

lemma x_sum {p : ℕ} {lam : Fin p → ℝ} {γ ρ : ℝ}
    (hphi : phi16b ρ lam γ = 0) : (∑ i, x16a lam γ i) = ρ ^ 2 * γ ^ 2 := by
  rw [phi_eq] at hphi
  simp only [x_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith [congrArg (fun z : ℝ => γ * z) hphi]

lemma sqrt_identity {p : ℕ} {lam : Fin p → ℝ} {γ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hγ : 0 < γ) (i : Fin p) :
    Real.sqrt (lam i) = (γ - x16a lam γ i) / (γ * Real.sqrt (x16a lam γ i)) := by
  have hx := x_pos hlam hγ i
  have hle := x_le_gamma hlam hγ i
  have hi := x_identity hlam hγ i
  have hsx := Real.sq_sqrt hx.le
  have hsl := Real.sq_sqrt (hlam i)
  have hsxp := Real.sqrt_pos.mpr hx
  have hslp := Real.sqrt_nonneg (lam i)
  apply (eq_div_iff (mul_pos hγ hsxp).ne').mpr
  have hsq : (Real.sqrt (lam i) * (γ * Real.sqrt (x16a lam γ i))) ^ 2 =
      (γ - x16a lam γ i) ^ 2 := by
    calc
      _ = γ ^ 2 * (Real.sqrt (x16a lam γ i)) ^ 2 * (Real.sqrt (lam i)) ^ 2 := by ring
      _ = _ := by rw [hsx, hsl, hi]
  nlinarith [mul_nonneg hslp (mul_pos hγ hsxp).le]

end WassShrinkageProof

open Matrix
open scoped BigOperators RealInnerProductSpace
open WassMMSE.Sandwich

namespace WassShrinkageProof

noncomputable def eigenColumns {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ := fun i j => v j i

lemma columns_orthogonal {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) : (eigenColumns v)ᵀ * eigenColumns v = 1 := by
  ext i j
  have h := (orthonormal_iff_ite.mp hv) i j
  simpa [Matrix.mul_apply, eigenColumns, PiLp.inner_apply, Matrix.one_apply, mul_comm] using h

lemma columns_orthogonal' {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) : eigenColumns v * (eigenColumns v)ᵀ = 1 :=
  mul_eq_one_comm.mp (columns_orthogonal hv)

lemma diag_factor {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) (d : Fin p → ℝ) :
    diagInBasis v d = eigenColumns v * Matrix.diagonal d * (eigenColumns v)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp [diagInBasis, Matrix.mul_diagonal, eigenColumns, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc, mul_comm]

lemma diag_mul {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (a b : Fin p → ℝ) :
    diagInBasis v a * diagInBasis v b = diagInBasis v (fun i => a i * b i) := by
  simp only [diag_factor]
  calc
    _ = eigenColumns v * Matrix.diagonal a *
        ((eigenColumns v)ᵀ * eigenColumns v) * Matrix.diagonal b * (eigenColumns v)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [columns_orthogonal hv]; simp [Matrix.mul_assoc]

lemma diag_one {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) : diagInBasis v (fun _ => 1) = 1 := by
  simpa [diag_factor] using columns_orthogonal' hv

lemma diag_transpose {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) (d : Fin p → ℝ) :
    (diagInBasis v d)ᵀ = diagInBasis v d := by
  ext i j
  simp [diagInBasis, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

lemma diag_add {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) (a b : Fin p → ℝ) :
    diagInBasis v (a + b) = diagInBasis v a + diagInBasis v b := by
  simp [diagInBasis, add_smul, Finset.sum_add_distrib]

lemma diag_sub {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) (a b : Fin p → ℝ) :
    diagInBasis v (a - b) = diagInBasis v a - diagInBasis v b := by
  simp [diagInBasis, sub_smul, Finset.sum_sub_distrib]

lemma diag_smul {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) (c : ℝ) (a : Fin p → ℝ) :
    diagInBasis v (c • a) = c • diagInBasis v a := by
  simp [diagInBasis, Finset.smul_sum, smul_smul]

lemma diag_psd {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) {d : Fin p → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (diagInBasis v d).PosSemidef := by
  rw [diag_factor]
  simpa using (Matrix.PosSemidef.diagonal hd).mul_mul_conjTranspose_same (eigenColumns v)

lemma diag_pd {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i) :
    (diagInBasis v d).PosDef := by
  rw [diag_factor]
  apply (show (Matrix.diagonal d).PosDef from Matrix.PosDef.diagonal hd).mul_mul_conjTranspose_same
  intro x y hxy
  have h := congrArg (fun z => z ᵥ* (eigenColumns v)ᵀ) hxy
  simpa only [Matrix.vecMul_vecMul, columns_orthogonal' hv, Matrix.vecMul_one] using h

noncomputable def givenBasis {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  (basisOfLinearIndependentOfCardEqFinrank' v hv.linearIndependent (by simp)).toOrthonormalBasis
    (by simpa using hv)

lemma givenBasis_apply {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (i : Fin p) : givenBasis hv i = v i := by
  simp [givenBasis, Module.Basis.coe_toOrthonormalBasis]

lemma coordinate_sq_sum {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (z : EuclideanSpace ℝ (Fin p)) :
    (∑ i, ⟪v i, z⟫ ^ 2) = ‖z‖ ^ 2 := by
  simpa only [givenBasis_apply] using (givenBasis hv).sum_sq_inner_right z

lemma frob_outer {p : ℕ} (z : EuclideanSpace ℝ (Fin p)) (X : Matrix (Fin p) (Fin p) ℝ) :
    frob (vecMulVec z.ofLp z.ofLp) X = z.ofLp ⬝ᵥ (X *ᵥ z.ofLp) := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma diag_qform {p : ℕ} (v : Fin p → EuclideanSpace ℝ (Fin p)) (d : Fin p → ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    frob (vecMulVec z.ofLp z.ofLp) (diagInBasis v d) = ∑ i, d i * ⟪v i, z⟫ ^ 2 := by
  rw [frob_outer]
  simp only [diagInBasis, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm (v i).ofLp z.ofLp]
  simp only [op_smul_eq_mul]
  ring

lemma diag_trace {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (d : Fin p → ℝ) : (diagInBasis v d).trace = ∑ i, d i := by
  rw [diag_factor, Matrix.trace_mul_cycle]
  simp [columns_orthogonal hv]

lemma diag_frob {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (a b : Fin p → ℝ) :
    frob (diagInBasis v a) (diagInBasis v b) = ∑ i, a i * b i := by
  rw [frob, diag_transpose, diag_mul hv, diag_trace hv]

lemma lambda_nonneg {p : ℕ} {Sh : Matrix (Fin p) (Fin p) ℝ}
    (hSh : Sh.PosSemidef) {lam : Fin p → ℝ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (hdecomp : Sh = diagInBasis v lam) : ∀ i, 0 ≤ lam i := by
  intro i
  have h := hSh.dotProduct_mulVec_nonneg (v i).ofLp
  simp only [star_trivial] at h
  rw [hdecomp, ← frob_outer, diag_qform] at h
  simpa [orthonormal_iff_ite.mp hv] using h

end WassShrinkageProof

open Matrix
open scoped BigOperators
open WassMMSE.Sandwich

namespace WassShrinkageProof

lemma logdet_lt_trace_sub {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) (hne : C ≠ 1) : Real.log C.det < C.trace - p := by
  have hex : ∃ i, hC.1.eigenvalues i ≠ 1 := by
    by_contra! h
    apply hne
    rw [hC.1.spectral_theorem]
    have he : (RCLike.ofReal ∘ hC.1.eigenvalues) = (fun _ : Fin p => (1 : ℝ)) := by
      funext i
      simp [h i]
    rw [he]
    simp
  have hs : (∑ i, Real.log (hC.1.eigenvalues i)) < ∑ i, (hC.1.eigenvalues i - 1) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)
    · obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_univ _, Real.log_lt_sub_one_of_pos (hC.eigenvalues_pos i) hi⟩
  rw [hC.1.det_eq_prod_eigenvalues, Real.log_prod (by intro i _; exact ne_of_gt (hC.eigenvalues_pos i))]
  simpa [hC.1.trace_eq_sum_eigenvalues, Finset.sum_sub_distrib] using hs

lemma strict_logdet_bound {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.PosDef) (hne : X ≠ diagInBasis v d) :
    -Real.log (diagInBasis v d).det + (p : ℝ) <
      -Real.log X.det + frob (diagInBasis v (fun i => (d i)⁻¹)) X := by
  let P := diagInBasis v (fun i => Real.sqrt (d i))
  let R := diagInBasis v (fun i => (Real.sqrt (d i))⁻¹)
  have hs (i) : 0 < Real.sqrt (d i) := Real.sqrt_pos.2 (hd i)
  have hPR : P * R = 1 := by
    dsimp [P, R]
    rw [diag_mul hv]
    simpa [ne_of_gt (hs _)] using diag_one hv
  have hRP : R * P = 1 := mul_eq_one_comm.mp hPR
  have hPP : P * P = diagInBasis v d := by
    dsimp [P]
    rw [diag_mul hv]
    congr 1
    funext i
    nlinarith [Real.sq_sqrt (le_of_lt (hd i))]
  have hRR : R * R = diagInBasis v (fun i => (d i)⁻¹) := by
    dsimp [R]
    rw [diag_mul hv]
    congr 1
    funext i
    rw [← _root_.mul_inv_rev]
    congr 1
    nlinarith [Real.sq_sqrt (le_of_lt (hd i))]
  have hRt : Rᵀ = R := diag_transpose _ _
  have hRinj : Function.Injective R.mulVec := by
    intro x y hxy
    have h := congrArg (fun z => P *ᵥ z) hxy
    simpa only [Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec] using h
  let C := R * X * R
  have hC : C.PosDef := by
    simpa [C, hRt] using hX.conjTranspose_mul_mul_same hRinj
  have hPCP : P * C * P = X := by
    dsimp [C]
    calc
      _ = (P * R) * X * (R * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPR, hRP, Matrix.one_mul, Matrix.mul_one]
  have hneC : C ≠ 1 := by
    intro h
    apply hne
    rw [h, Matrix.mul_one, hPP] at hPCP
    exact hPCP.symm
  have htr : C.trace = frob (diagInBasis v (fun i => (d i)⁻¹)) X := by
    dsimp [C]
    rw [Matrix.trace_mul_cycle]
    rw [hRR, frob, diag_transpose]
  have hD := diag_pd hv hd
  have hdet : C.det * (diagInBasis v d).det = X.det := by
    have h := congrArg Matrix.det hPCP
    have hpp := congrArg Matrix.det hPP
    simp only [Matrix.det_mul] at h hpp
    rw [← hpp]
    calc
      _ = P.det * C.det * P.det := by ring
      _ = _ := h
  have hlog : Real.log X.det = Real.log C.det + Real.log (diagInBasis v d).det := by
    rw [← hdet, Real.log_mul (ne_of_gt hC.det_pos) (ne_of_gt hD.det_pos)]
  have h := logdet_lt_trace_sub hC hneC
  rw [htr] at h
  linarith

end WassShrinkageProof

open WassShrinkageProof WassMMSE.Sandwich WassInvCov.Shrinkage
open scoped BigOperators RealInnerProductSpace

namespace WassShrinkageProof

lemma lambda_pos {p : ℕ} {Sh : Matrix (Fin p) (Fin p) ℝ}
    (hSh : Sh.PosDef) {lam : Fin p → ℝ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (hdecomp : Sh = diagInBasis v lam) : ∀ i, 0 < lam i := by
  intro i
  have hvi : (v i).ofLp ≠ 0 := by
    intro he
    apply hv.ne_zero i
    ext j
    exact congrFun he j
  have h := hSh.dotProduct_mulVec_pos hvi
  simp only [star_trivial] at h
  rw [hdecomp, ← frob_outer, diag_qform] at h
  simpa [orthonormal_iff_ite.mp hv] using h

lemma diag_gap {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) (d : Fin p → ℝ) (γ : ℝ) :
    γ • (1 : Matrix (Fin p) (Fin p) ℝ) - diagInBasis v d =
      diagInBasis v (fun i => γ - d i) := by
  calc
    _ = γ • diagInBasis v (fun _ => 1) - diagInBasis v d := by rw [diag_one hv]
    _ = diagInBasis v (γ • (fun _ : Fin p => (1 : ℝ))) - diagInBasis v d := by
      rw [diag_smul]
    _ = diagInBasis v ((γ • (fun _ : Fin p => (1 : ℝ))) - d) := (diag_sub v _ _).symm
    _ = _ := by congr 1; funext i; simp

lemma diag_inv {p : ℕ} {v : Fin p → EuclideanSpace ℝ (Fin p)}
    (hv : Orthonormal ℝ v) {d : Fin p → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagInBasis v d)⁻¹ = diagInBasis v (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diag_mul hv]
  simpa [hd] using diag_one hv

lemma matrix_completed_square {p : ℕ}
    (A R T : Matrix (Fin p) (Fin p) ℝ) (hA : A.PosDef)
    (hR : Rᵀ = R) (hT : Tᵀ = T) (γ : ℝ) :
    frob (R * R) (γ • (1 : Matrix (Fin p) (Fin p) ℝ) - A) ≤
      γ * frob (R - T) (R - T) - γ * (T * T).trace +
        γ ^ 2 * frob A⁻¹ (T * T) := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAiT : A * (A⁻¹ * T) = T := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.one_mul]
  have hAiAR : A⁻¹ * (A * R) = R := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
  have hInvT : (A⁻¹)ᵀ = A⁻¹ := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hA.1.inv
  let U := R - γ • (A⁻¹ * T)
  have hidentity : Uᵀ * A * U =
      R * A * R - γ • (R * T) - γ • (T * R) + γ ^ 2 • (T * A⁻¹ * T) := by
    dsimp [U]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
      hInvT, hR, hT, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, sub_smul, smul_smul]
    simp only [Matrix.mul_assoc, hAiT, hAiAR]
    rw [pow_two]
    abel
  have hnonneg : 0 ≤ (Uᵀ * A * U).trace := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hA.posSemidef.conjTranspose_mul_mul_same U).trace_nonneg
  rw [hidentity] at hnonneg
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hnonneg
  have hcycleR : (R * A * R).trace = (R * R * A).trace :=
    Matrix.trace_mul_cycle R A R
  have hcycleT : (T * A⁻¹ * T).trace = (A⁻¹ * (T * T)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (T * T) A⁻¹]
  rw [hcycleR, hcycleT] at hnonneg
  unfold frob
  simp only [Matrix.transpose_mul, hR, hT, Matrix.transpose_sub, hInvT,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  nlinarith [hnonneg]

lemma estimator_obj6_value {p : ℕ} {ρ γ : ℝ} {lam : Fin p → ℝ}
    (hlam : ∀ i, 0 < lam i) (hγ : 0 < γ) (hroot : phi16b ρ lam γ = 0)
    {v : Fin p → EuclideanSpace ℝ (Fin p)} (hv : Orthonormal ℝ v)
    {Sh : Matrix (Fin p) (Fin p) ℝ} (hdecomp : Sh = diagInBasis v lam) :
    obj6 ρ Sh (shrinkageEstimator lam v γ) γ =
      -Real.log (shrinkageEstimator lam v γ).det + (p : ℝ) := by
  have hnon : ∀ i, 0 ≤ lam i := fun i => (hlam i).le
  have hgap (i : Fin p) : 0 < γ - x16a lam γ i := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (x_le_gamma hnon hγ i)
    intro he
    exact (hlam i).ne' ((x_eq_gamma_iff hnon hγ i).mp he)
  have hpoint (i : Fin p) :
      γ ^ 2 * ((γ - x16a lam γ i)⁻¹ * lam i) - γ * lam i =
        (γ - x16a lam γ i) / γ := by
    have hi := x_identity hnon hγ i
    have hp : γ * x16a lam γ i / (γ - x16a lam γ i) * lam i =
        (γ - x16a lam γ i) / γ := by
      field_simp [hγ.ne', (hgap i).ne']
      nlinarith [hi]
    calc
      _ = γ * x16a lam γ i / (γ - x16a lam γ i) * lam i := by
        field_simp [(hgap i).ne']
        ring
      _ = _ := hp
  have hsum : γ ^ 2 * (∑ i, (γ - x16a lam γ i)⁻¹ * lam i) - γ * (∑ i, lam i) =
      ∑ i, (γ - x16a lam γ i) / γ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hpoint i)
  have htotal : γ * ρ ^ 2 + (∑ i, (γ - x16a lam γ i) / γ) = (p : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, x_sum hroot]
    field_simp [hγ.ne']
    ring
  unfold obj6
  change -Real.log (shrinkageEstimator lam v γ).det + γ * (ρ ^ 2 - Sh.trace) +
      γ ^ 2 * frob (γ • (1 : Matrix (Fin p) (Fin p) ℝ) - diagInBasis v (x16a lam γ))⁻¹ Sh = _
  rw [diag_gap hv, diag_inv hv (fun i => (hgap i).ne'), hdecomp,
    diag_trace hv, diag_frob hv]
  nlinarith [hsum, htotal]

end WassShrinkageProof

theorem solution {p : ℕ} (hp : 0 < p) (ρ : ℝ) (hρ : 0 < ρ)
    (Sh : Matrix (Fin p) (Fin p) ℝ) (hSh : Sh.PosDef) (lam : Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin p)) (hv : Orthonormal ℝ v)
    (hdecomp : Sh = ∑ i, lam i • Matrix.vecMulVec (v i).ofLp (v i).ofLp)
    (γs : ℝ) (hγs : 0 < γs) (hroot : phi16b ρ lam γs = 0) :
    (γs • (1 : Matrix (Fin p) (Fin p) ℝ) - shrinkageEstimator lam v γs).PosDef ∧
    (shrinkageEstimator lam v γs).PosDef ∧
    ∀ (X : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ), X.PosDef →
      (γ • (1 : Matrix (Fin p) (Fin p) ℝ) - X).PosDef →
      obj6 ρ Sh (shrinkageEstimator lam v γs) γs ≤ obj6 ρ Sh X γ := by
  have hlam := lambda_pos hSh hv hdecomp
  have hnon : ∀ i, 0 ≤ lam i := fun i => (hlam i).le
  have hx := x_pos hnon hγs
  have hgap (i : Fin p) : 0 < γs - x16a lam γs i := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (x_le_gamma hnon hγs i)
    intro he
    exact (hlam i).ne' ((x_eq_gamma_iff hnon hγs i).mp he)
  have hD : (shrinkageEstimator lam v γs).PosDef := diag_pd hv hx
  have hAstar : (γs • (1 : Matrix (Fin p) (Fin p) ℝ) -
      shrinkageEstimator lam v γs).PosDef := by
    change (γs • (1 : Matrix (Fin p) (Fin p) ℝ) - diagInBasis v (x16a lam γs)).PosDef
    rw [diag_gap hv]
    exact diag_pd hv hgap
  let S := diagInBasis v (fun i => (x16a lam γs i)⁻¹)
  let R := diagInBasis v (fun i => (Real.sqrt (x16a lam γs i))⁻¹)
  let T := diagInBasis v (fun i => Real.sqrt (lam i))
  have hRR : R * R = S := by
    dsimp [R, S]
    rw [diag_mul hv]
    congr 1
    funext i
    rw [← _root_.mul_inv_rev]
    congr 1
    nlinarith [Real.sq_sqrt (hx i).le]
  have hTT : T * T = Sh := by
    change _ = diagInBasis v lam at hdecomp
    rw [hdecomp]
    dsimp [T]
    rw [diag_mul hv]
    congr 1
    funext i
    nlinarith [Real.sq_sqrt (hnon i)]
  have hdiff (i : Fin p) :
      (Real.sqrt (x16a lam γs i))⁻¹ - Real.sqrt (lam i) =
        Real.sqrt (x16a lam γs i) / γs := by
    rw [sqrt_identity hnon hγs i]
    have hs := Real.sqrt_pos.mpr (hx i)
    field_simp [hγs.ne', hs.ne']
    nlinarith [Real.sq_sqrt (hx i).le]
  have hcost : frob (R - T) (R - T) = ρ ^ 2 := by
    dsimp [R, T]
    rw [← diag_sub, diag_frob hv]
    simp only [Pi.sub_apply]
    simp_rw [hdiff, ← pow_two, div_pow, Real.sq_sqrt (hx _).le]
    rw [← Finset.sum_div, x_sum hroot]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hγs.ne')
  have hRt : Rᵀ = R := diag_transpose _ _
  have hTt : Tᵀ = T := diag_transpose _ _
  have hlog (X : Matrix (Fin p) (Fin p) ℝ) (hX : X.PosDef) :
      -Real.log (shrinkageEstimator lam v γs).det + (p : ℝ) ≤
        -Real.log X.det + frob S X := by
    by_cases he : X = shrinkageEstimator lam v γs
    · subst X
      have hf : frob S (shrinkageEstimator lam v γs) = (p : ℝ) := by
        change frob (diagInBasis v _) (diagInBasis v _) = _
        rw [diag_frob hv]
        simp [ne_of_gt (hx _)]
      rw [hf]
    · exact (strict_logdet_bound hv hx hX he).le
  refine ⟨hAstar, hD, ?_⟩
  intro X γ hX hA
  have hbound := matrix_completed_square (γ • (1 : Matrix (Fin p) (Fin p) ℝ) - X)
    R T hA hRt hTt γ
  have hrecover : γ • (1 : Matrix (Fin p) (Fin p) ℝ) - (γ • 1 - X) = X := by abel
  rw [hrecover, hRR, hTT, hcost] at hbound
  rw [estimator_obj6_value hlam hγs hroot hv hdecomp]
  unfold obj6
  nlinarith [hlog X hX]

#print axioms solution
