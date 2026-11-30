-- Prove2me | solution 1 for QuarticGauss390.EigenBound.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:08:55.94006+00:00
-- url     : https://prove2.me/submissions/903eedcd-7421-47c8-b973-0278e4e493c0

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian
import Definitions.hex_63.hex_13.Def_QuarticGauss390_EigenBound_Moments
import Definitions.hex_96.hex_03.Def_QuarticGauss390_EigenBound_MatrixNorms
import Theorems.hex_74.hex_de.Thm_QuarticGauss390_EigenBound_lemma_4_1
import Theorems.hex_2e.hex_07.Thm_QuarticGauss390_EigenBound_lemma_3_2
import Theorems.hex_7a.hex_64.Thm_QuarticGauss390_EigenBound_lemma_2_6
import Theorems.hex_df.hex_d1.Thm_QuarticGauss390_EigenBound_eq_2_4
import Theorems.hex_9b.hex_01.Thm_QuarticGauss390_EigenBound_claim_2_3
import Theorems.hex_3c.hex_5e.Thm_QuarticGauss390_EigenBound_gaussian_quadMoments_sq_le
import Theorems.hex_d1.hex_c2.Thm_QuarticGauss390_EigenBound_vacuum_exists

open Matrix
open scoped ComplexOrder

namespace QG390L4x
open QuarticGauss390.EigenBound

lemma c_anti {n : ℕ} (C : CAR n) {i j : Fin (2 * n)} (h : i ≠ j) :
    C.c i * C.c j = -(C.c j * C.c i) := by
  have := C.anticomm i j
  rw [if_neg h] at this
  exact eq_neg_of_add_eq_zero_left this

lemma qOp_comm {n : ℕ} (C : CAR n) (p r : Pair n)
    (h1 : p.1.1 ≠ r.1.1) (h2 : p.1.1 ≠ r.1.2) (h3 : p.1.2 ≠ r.1.1) (h4 : p.1.2 ≠ r.1.2) :
    qOp C p * qOp C r = qOp C r * qOp C p := by
  unfold qOp
  simp only [smul_mul_smul_comm]
  congr 1
  set a := C.c p.1.1
  set b := C.c p.1.2
  set c := C.c r.1.1
  set d := C.c r.1.2
  have hbc : b * c = -(c * b) := c_anti C h3
  have hbd : b * d = -(d * b) := c_anti C h4
  have hac : a * c = -(c * a) := c_anti C h1
  have had : a * d = -(d * a) := c_anti C h2
  calc a * b * (c * d) = a * (b * c) * d := by noncomm_ring
    _ = -(a * c * (b * d)) := by rw [hbc]; noncomm_ring
    _ = -(a * c * -(d * b)) := by rw [hbd]
    _ = (a * c) * d * b := by noncomm_ring
    _ = -(c * a) * d * b := by rw [hac]
    _ = -(c * (a * d) * b) := by noncomm_ring
    _ = -(c * -(d * a) * b) := by rw [had]
    _ = c * d * (a * b) := by noncomm_ring

lemma coef_symm {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    (coefMatrix C (quartic C w)).IsSymm := by
  obtain ⟨h0, -, -, h3⟩ := claim_2_3 hn C w
  ext p r
  simp only [transpose_apply]
  by_cases hov : (p.1.1 = r.1.1 ∨ p.1.1 = r.1.2 ∨ p.1.2 = r.1.1 ∨ p.1.2 = r.1.2)
  · have hov' : (r.1.1 = p.1.1 ∨ r.1.1 = p.1.2 ∨ r.1.2 = p.1.1 ∨ r.1.2 = p.1.2) := by
      rcases hov with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    rw [h0 p r hov, h0 r p hov']
  · push Not at hov
    obtain ⟨h1, h2, h3', h4⟩ := hov
    have e1 := h3 p r
    have e2 := h3 r p
    rw [mul_assoc, qOp_comm C p r h1 h2 h3' h4, ← mul_assoc] at e1
    have := e1.symm.trans e2
    exact_mod_cast this.symm

lemma qOp_herm {n : ℕ} (C : CAR n) (s : Pair n) : (qOp C s)ᴴ = qOp C s := by
  unfold qOp
  rw [conjTranspose_smul, conjTranspose_mul, (C.herm _).eq, (C.herm _).eq,
    c_anti C (ne_of_lt s.2).symm]
  simp [Complex.conj_I]

lemma moment_symm_of {n : ℕ} (C : CAR n) (X : Op n) (hX : X.IsHermitian) :
    (momentMatrix C X).IsSymm := by
  ext p r
  simp only [momentMatrix, transpose_apply, of_apply]
  have : (X * qOp C r * qOp C p).trace = star ((X * qOp C p * qOp C r).trace) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, qOp_herm, hX.eq]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  simp

lemma symm_apply {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) (i j : ι) : A j i = A i j := by
  simpa using congrFun (congrFun hA i) j

lemma coefHam_herm {n : ℕ} (C : CAR n) (A : Matrix (Pair n) (Pair n) ℝ) (hA : A.IsSymm) :
    (coefHam C A).IsHermitian := by
  unfold IsHermitian coefHam
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, qOp_herm,
    Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [symm_apply hA]

lemma quartic_herm {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ) :
    (quartic C w).IsHermitian := by
  obtain ⟨-, -, hH, -⟩ := claim_2_3 hn C w
  have h := coefHam_herm C _ (coef_symm hn C w)
  rw [hH] at h
  unfold IsHermitian at h ⊢
  rw [conjTranspose_smul] at h
  have h6 : star (6 : ℂ) = 6 := by simp
  rw [h6] at h
  exact smul_right_injective _ (by norm_num : (6 : ℂ) ≠ 0) h

lemma trace_vmv_mul {n : ℕ} (ψ : Vec n) (X : Op n) :
    (vecMulVec ψ (star ψ) * X).trace = star ψ ⬝ᵥ (X *ᵥ ψ) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma expect_pureProj {n : ℕ} (ψ : Vec n) (X : Op n) :
    expect (pureProj ψ) X = star ψ ⬝ᵥ (X *ᵥ ψ) := trace_vmv_mul ψ X

lemma isDensity_pureProj {n : ℕ} (ψ : Vec n) (hψ : IsState ψ) : IsDensity (pureProj ψ) :=
  ⟨posSemidef_vecMulVec_self_star ψ, by rw [pureProj, trace_vecMulVec, dotProduct_comm]; exact hψ⟩

lemma dot_self_re {n : ℕ} (v : Vec n) : (star v ⬝ᵥ v).re = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (v i) = (starRingEnd ℂ) (v i) from rfl, Complex.conj_mul']
  norm_cast

lemma abs_dot_le {n : ℕ} (R : Op n) (v : Vec n) :
    ‖star v ⬝ᵥ (R *ᵥ v)‖ ≤ opNorm R * (star v ⬝ᵥ v).re := by
  rw [dot_self_re]
  have h1 : star v ⬝ᵥ (R *ᵥ v) =
      inner ℂ (WithLp.toLp 2 v) (toEuclideanCLM (𝕜 := ℂ) R (WithLp.toLp 2 v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanCLM_toLp, dotProduct_comm]
  rw [h1]
  calc _ ≤ ‖WithLp.toLp 2 v‖ * ‖toEuclideanCLM (𝕜 := ℂ) R (WithLp.toLp 2 v)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 v‖ * (opNorm R * ‖WithLp.toLp 2 v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = opNorm R * ‖WithLp.toLp 2 v‖ ^ 2 := by ring

lemma abs_expect_re_le {n : ℕ} (ρ : Op n) (hρ : IsDensity ρ) (R : Op n) :
    |(expect ρ R).re| ≤ opNorm R := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ.1
  have htr : ∑ i, (star (v i) ⬝ᵥ v i).re = 1 := by
    have := hρ.2
    rw [hv, trace_sum] at this
    simp only [trace_vecMulVec] at this
    rw [← Complex.re_sum]
    have h' : ∑ i, star (v i) ⬝ᵥ v i = ∑ i, v i ⬝ᵥ star (v i) :=
      Finset.sum_congr rfl fun i _ => dotProduct_comm _ _
    rw [h', this, Complex.one_re]
  have he : expect ρ R = ∑ i, star (v i) ⬝ᵥ (R *ᵥ v i) := by
    rw [expect, hv, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => trace_vmv_mul _ _
  rw [he, Complex.re_sum]
  calc |∑ i, (star (v i) ⬝ᵥ (R *ᵥ v i)).re| ≤ ∑ i, |(star (v i) ⬝ᵥ (R *ᵥ v i)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, opNorm R * (star (v i) ⬝ᵥ v i).re :=
        Finset.sum_le_sum fun i _ => (Complex.abs_re_le_norm _).trans (abs_dot_le R (v i))
    _ = opNorm R := by rw [← Finset.mul_sum, htr, mul_one]

lemma frob_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobNorm]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma trace_self_symm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq, symm_apply hA]

lemma energy_eq {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (w : Finset (Fin (2 * n)) → ℝ)
    (ρ : Op n) (hρ : IsDensity ρ) :
    (expect ρ (quartic C w)).re = (coefMatrix C (quartic C w) * momentMatrix C ρ).trace / 6 := by
  have hsymm := coef_symm hn C w
  obtain ⟨-, h24, -⟩ := eq_2_4 hn C
  obtain ⟨-, -, hHC, -⟩ := claim_2_3 hn C w
  have h := h24 ρ hρ _ hsymm
  rw [hHC] at h
  have : expect ρ ((6 : ℂ) • quartic C w) = 6 * expect ρ (quartic C w) := by
    simp [expect, trace_smul]
  rw [this] at h
  have h' : expect ρ (quartic C w) =
      (((coefMatrix C (quartic C w) * momentMatrix C ρ).trace / 6 : ℝ) : ℂ) := by
    push_cast; rw [← h]; ring
  rw [h', Complex.ofReal_re]

end QG390L4x
namespace QG390L4x
open QuarticGauss390.EigenBound

lemma dot_self_eq {n : ℕ} (v : Vec n) : star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (v i) = (starRingEnd ℂ) (v i) from rfl, Complex.conj_mul']
  simp

lemma norm_sq_toLp_real {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

end QG390L4x

open QuarticGauss390.EigenBound QG390L4x in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : CAR n) (r : Finset (Fin (2 * n)) → ℝ)
    (hR : normTrace n (quartic C r * quartic C r) = 1)
    (hCR : opNorm (coefMatrix C (quartic C r)) ≤ 1 / Real.sqrt n) :
    opNorm (quartic C r) ≤ 5 / 2 * Real.sqrt n := by
  have hsymm := coef_symm hn C r
  have hRh := quartic_herm hn C r
  obtain ⟨-, htr2, -, -⟩ := claim_2_3 hn C r
  obtain ⟨-, hpsd⟩ := lemma_4_1 hn C r
  obtain ⟨-, h24, -⟩ := eq_2_4 hn C
  have hs : sigma n (quartic C r) = 1 := by
    simp only [sigma, hR, Complex.one_re, Real.sqrt_one]
  simp only [hs] at hpsd htr2
  set R := quartic C r with hRdef
  set Cm := coefMatrix C R with hCm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum6 : ∑ p, ∑ a, Cm p a ^ 2 = 6 := by
    rw [← trace_self_symm Cm hsymm, htr2]; norm_num
  set A := Cm * Cm with hA
  have hAsym : A.IsSymm := by
    unfold Matrix.IsSymm; rw [hA, transpose_mul, hsymm]
  have hAherm : A.IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hAsym
  have hApsd : A.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Cm
    rwa [conjTranspose_eq_transpose_of_trivial, hsymm] at this
  have hnuc : nuclearNorm hAherm = 6 := by
    unfold nuclearNorm
    have h1 : ∑ i, |hAherm.eigenvalues i| = ∑ i, hAherm.eigenvalues i :=
      Finset.sum_congr rfl fun i _ => abs_of_nonneg (hApsd.eigenvalues_nonneg i)
    rw [h1]
    have h2 := hAherm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h2
    rw [← h2, hA, htr2]; norm_num
  have htrf : ∀ X : Matrix (Pair n) (Pair n) ℝ,
      (A * X).trace = ∑ p, (fun a => Cm p a) ⬝ᵥ (X *ᵥ fun a => Cm p a) := by
    intro X
    rw [hA, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    simp only [trace, diag, mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show Cm b p = Cm p b from symm_apply hsymm p b]
  have hop2 : opNorm Cm ^ 2 ≤ 1 / n := by
    have h0 : 0 ≤ opNorm Cm := norm_nonneg _
    calc opNorm Cm ^ 2 ≤ (1 / Real.sqrt n) ^ 2 := pow_le_pow_left₀ h0 hCR 2
      _ = 1 / n := by rw [div_pow, Real.sq_sqrt hnpos.le, one_pow]
  have hG : ∀ g : Vec n, IsGaussian C g → (A * momentMatrix C (pureProj g)).trace ≤ 13 := by
    intro g hg
    obtain ⟨-, -, hvar⟩ := lemma_2_6 hn C g hg
    set μ := quadMoments C (pureProj g) with hμ
    set V := momentMatrix C (pureProj g) - vecMulVec μ μ with hV
    have hM : momentMatrix C (pureProj g) = V + vecMulVec μ μ := by rw [hV, sub_add_cancel]
    have hvmv : ∀ y : Pair n → ℝ, y ⬝ᵥ (vecMulVec μ μ *ᵥ y) = (y ⬝ᵥ μ) ^ 2 := by
      intro y
      simp only [dotProduct, mulVec, vecMulVec_apply]
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hmu : ∑ p, ((fun a => Cm p a) ⬝ᵥ μ) ^ 2 ≤ 1 := by
      have h1 := ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) Cm) (WithLp.toLp 2 μ)
      rw [toEuclideanCLM_toLp] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, norm_sq_toLp_real, norm_sq_toLp_real] at h2
      have h3 := gaussian_quadMoments_sq_le C g hg
      have h4 : opNorm Cm ^ 2 * ∑ p, μ p ^ 2 ≤ 1 / n * n :=
        mul_le_mul hop2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      rw [div_mul_cancel₀ _ hnpos.ne'] at h4
      exact h2.trans h4
    rw [htrf, hM]
    simp only [add_mulVec, dotProduct_add, hvmv, Finset.sum_add_distrib]
    have hVb : ∑ p, (fun a => Cm p a) ⬝ᵥ (V *ᵥ fun a => Cm p a) ≤ 12 := by
      calc _ ≤ ∑ p, 2 * ∑ a, Cm p a ^ 2 :=
            Finset.sum_le_sum fun p _ => ((hvar fun a => Cm p a).2)
        _ = 12 := by rw [← Finset.mul_sum, hsum6]; norm_num
    linarith
  have hSle : sSup {e : ℝ | ∃ g : Vec n, IsGaussian C g ∧
      e = (A * momentMatrix C (pureProj g)).trace} ≤ 13 := by
    apply csSup_le
    · obtain ⟨g, hgs, hg0⟩ := vacuum_exists C 1 (Matrix.orthogonalGroup (Fin (2 * n)) ℝ).one_mem
      exact ⟨_, g, ⟨hgs, 1, (Matrix.orthogonalGroup (Fin (2 * n)) ℝ).one_mem, hg0⟩, rfl⟩
    · rintro e ⟨g, hg, rfl⟩
      exact hG g hg
  have hHA : ∀ ψ : Vec n, IsState ψ → (star ψ ⬝ᵥ (coefHam C A *ᵥ ψ)).re ≤ 25 := by
    intro ψ hψ
    have hρ := isDensity_pureProj ψ hψ
    have h := h24 (pureProj ψ) hρ A hAsym
    rw [expect_pureProj] at h
    rw [h, Complex.ofReal_re]
    have := lemma_3_2 hn C (pureProj ψ) hρ A hAherm
    rw [hnuc] at this
    linarith
  have hR2 : ∀ ψ : Vec n, IsState ψ → (star ψ ⬝ᵥ ((R * R) *ᵥ ψ)).re ≤ 25 * n / 4 := by
    intro ψ hψ
    have hq := hpsd.dotProduct_mulVec_nonneg ψ
    rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hψ] at hq
    have hq' := (Complex.nonneg_iff.mp hq).1
    have hc : ((n : ℂ) / 4) = ((n / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hc] at hq'
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, mul_one,
      Complex.one_re, Complex.ofReal_re, one_pow] at hq'
    have := mul_le_mul_of_nonneg_left (hHA ψ hψ) (by positivity : (0:ℝ) ≤ n / 4)
    nlinarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  set ψ := WithLp.ofLp x with hψdef
  have hxψ : x = WithLp.toLp 2 ψ := rfl
  have hψs : IsState ψ := by
    unfold IsState; rw [dot_self_eq, ← hxψ, hx]; simp
  rw [hxψ, toEuclideanCLM_toLp]
  have hsq : ‖WithLp.toLp 2 (R *ᵥ ψ)‖ ^ 2 = (star ψ ⬝ᵥ ((R * R) *ᵥ ψ)).re := by
    rw [← dot_self_re, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hRh.eq]
  have hb := hR2 ψ hψs
  rw [← hsq] at hb
  have h52 : (5 / 2 * Real.sqrt n) ^ 2 = 25 * n / 4 := by
    rw [mul_pow, Real.sq_sqrt hnpos.le]; ring
  rw [← h52] at hb
  exact abs_le_of_sq_le_sq' hb (by positivity) |>.2
