-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.davis_kahan_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:34.971601+00:00
-- url     : https://prove2.me/submissions/748005b7-1a10-4e57-9286-ae8cce6a72e2

import Mathlib
import Theorems.hex_be.hex_e5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_le_of_rayleigh
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.SHPaux
lemma eig_bound (A B C m x0 y0 x1 y1 : ℝ) (hB : 0 ≤ B) (hAC : 0 < A - C)
    (e0r : A * x0 + B * x1 = m * x0) (e0i : A * y0 + B * y1 = m * y0)
    (e1r : B * x0 + C * x1 = m * x1) (e1i : B * y0 + C * y1 = m * y1) (hm : A ≤ m) :
    B ^ 2 * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) ≤ ((A - C + B) ^ 2 + B ^ 2) * (x1 ^ 2 + y1 ^ 2) := by
  have h4 : B ^ 2 * (x0 ^ 2 + y0 ^ 2) = (m - C) ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
    have a1 : B * x0 = (m - C) * x1 := by linarith
    have a2 : B * y0 = (m - C) * y1 := by linarith
    have : B ^ 2 * (x0 ^ 2 + y0 ^ 2) = (B * x0) ^ 2 + (B * y0) ^ 2 := by ring
    rw [this, a1, a2]; ring
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg x1) (sq_nonneg y1)) with h0 | hpos
  · have hx1 : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    have hy1 : y1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    rw [← h0] at h4
    have : B ^ 2 * (x0 ^ 2 + y0 ^ 2) = 0 := by rw [h4]; ring
    subst hx1 hy1
    nlinarith
  · have hsum : m * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) =
        A * (x0 ^ 2 + y0 ^ 2) + 2 * B * (x0 * x1 + y0 * y1) + C * (x1 ^ 2 + y1 ^ 2) := by
      linear_combination (-x0) * e0r - y0 * e0i - x1 * e1r - y1 * e1i
    have hcross : 2 * (x0 * x1 + y0 * y1) ≤ x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 := by
      nlinarith [sq_nonneg (x0 - x1), sq_nonneg (y0 - y1)]
    have hN : 0 < x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 := by nlinarith [sq_nonneg x0, sq_nonneg y0]
    have hmAB : m ≤ A + B := by
      by_contra hc
      push Not at hc
      have h1 : m * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) ≤ (A + B) * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) := by
        rw [hsum]
        have hB2 : 2 * B * (x0 * x1 + y0 * y1) ≤ B * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) := by
          have := mul_le_mul_of_nonneg_left hcross hB; linarith
        have hC : C * (x1 ^ 2 + y1 ^ 2) ≤ A * (x1 ^ 2 + y1 ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
        nlinarith
      nlinarith
    have hmc : (m - C) ^ 2 ≤ (A - C + B) ^ 2 := by
      have h1 : 0 ≤ m - C := by linarith
      have h2 : m - C ≤ A - C + B := by linarith
      nlinarith
    have : B ^ 2 * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) =
        (m - C) ^ 2 * (x1 ^ 2 + y1 ^ 2) + B ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
      rw [← h4]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hmc hpos.le]
lemma cs {β : Type} [Fintype β] (a w : β → ℂ) :
    Complex.normSq (star a ⬝ᵥ w) ≤ (star a ⬝ᵥ a).re * (star w ⬝ᵥ w).re := by
  have ha : (star a ⬝ᵥ a).re = ∑ i, ‖a i‖ ^ 2 := by
    simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]
  have hw : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
    simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]
  have h1 : ‖star a ⬝ᵥ w‖ ≤ ∑ i, ‖a i‖ * ‖w i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    congr 1; ext i; simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖w i‖)
  rw [ha, hw, ← Complex.sq_norm]
  have h0 : 0 ≤ ‖star a ⬝ᵥ w‖ := norm_nonneg _
  calc ‖star a ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖w i‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2
lemma rank_one_form {β : Type} [Fintype β] (a w : β → ℂ) :
    (star w ⬝ᵥ (vecMulVec a (star a) *ᵥ w)).re = Complex.normSq (star a ⬝ᵥ w) := by
  rw [vecMulVec_mulVec]
  have : MulOpposite.op (star a ⬝ᵥ w) • a = (star a ⬝ᵥ w) • a := by ext; simp [mul_comm]
  rw [this, dotProduct_smul, smul_eq_mul, star_dotProduct, Complex.normSq_apply]
  simp [Complex.mul_re]
noncomputable def ψv (p q : ℝ) : Fin 3 → ℂ := ![(p : ℂ), 0, (q : ℂ)]
noncomputable def uv (p q c s : ℝ) : Fin 3 → ℂ := ![((c * q : ℝ) : ℂ), (s : ℂ), ((-(c * p) : ℝ) : ℂ)]
def Prm : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, 0]
lemma M_eq (lam μ p q c s : ℝ) :
    Prm * ((lam : ℂ) • vecMulVec (ψv p q) (star (ψv p q)) +
        (μ : ℂ) • vecMulVec (uv p q c s) (star (uv p q c s))) * Prm =
      !![((lam * p ^ 2 + μ * (c * q) ^ 2 : ℝ) : ℂ), ((μ * (c * q) * s : ℝ) : ℂ), 0;
        ((μ * (c * q) * s : ℝ) : ℂ), ((μ * s ^ 2 : ℝ) : ℂ), 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Prm, ψv, uv, vecMulVec, Matrix.mul_apply, Matrix.diagonal]
  all_goals first | (left; trivial) | ring_nf
  all_goals simp
lemma ψ_norm (p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) : star (ψv p q) ⬝ᵥ ψv p q = 1 := by
  simp [ψv, dotProduct, Fin.sum_univ_three]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [show p * p + q * q = 1 by nlinarith]; simp
lemma u_norm (p q c s : ℝ) (h : p ^ 2 + q ^ 2 = 1) (h' : c ^ 2 + s ^ 2 = 1) :
    (star (uv p q c s) ⬝ᵥ uv p q c s).re = 1 := by
  simp [uv, dotProduct, Fin.sum_univ_three, Complex.mul_re]
  nlinarith
lemma u_perp (p q c s : ℝ) : star (uv p q c s) ⬝ᵥ ψv p q = 0 := by
  simp [uv, ψv, dotProduct, Fin.sum_univ_three]
  ring
lemma Prm_herm : Prmᴴ = Prm := by
  unfold Prm; rw [diagonal_conjTranspose]; congr 1; ext i; fin_cases i <;> simp
lemma Prm_idem : Prm * Prm = Prm := by
  unfold Prm; rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
lemma residual (p q : ℝ) : (star ((1 - Prm) *ᵥ ψv p q) ⬝ᵥ ((1 - Prm) *ᵥ ψv p q)).re = q ^ 2 := by
  simp [Prm, ψv, dotProduct, Fin.sum_univ_three, mulVec, Matrix.one_apply, Matrix.diagonal,
    Matrix.sub_apply, Complex.mul_re]
  ring
lemma nu_norm (μ : ℝ) (hμ : 0 ≤ μ) (u : Fin 3 → ℂ) (hu : (star u ⬝ᵥ u).re = 1) :
    ‖(μ : ℂ) • vecMulVec u (star u)‖ ≤ μ := by
  have hpsd : ((μ : ℂ) • vecMulVec u (star u)).PosSemidef :=
    (posSemidef_vecMulVec_self_star u).smul (by exact_mod_cast hμ)
  apply QuantumOnePCA369.PauliPCA.hermitian_opnorm_le_of_rayleigh _ hpsd.isHermitian
  intro x
  have h1 : (star x ⬝ᵥ (((μ : ℂ) • vecMulVec u (star u)) *ᵥ x)).re = μ * Complex.normSq (star u ⬝ᵥ x) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, rank_one_form]
  rw [h1, abs_of_nonneg (mul_nonneg hμ (Complex.normSq_nonneg _))]
  have := cs u x
  rw [hu, one_mul] at this
  exact mul_le_mul_of_nonneg_left this hμ
lemma final_arith (lam Δ r μ A B C a0 a1 : ℝ) (hΔ : 0 < Δ) (h4 : 4 * Δ ≤ lam) (hr : 0 < r)
    (hμ : μ = lam - Δ) (hrμ : μ * r ≤ Δ) (hACv : A - C = 2 * Δ - μ * r) (hB0 : 0 ≤ B)
    (hB2 : B ^ 2 = Δ * r * (lam - 2 * Δ)) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hN : 0 < a0 + a1)
    (key : B ^ 2 * (a0 + a1) ≤ ((A - C + B) ^ 2 + B ^ 2) * a1) :
    lam / (20 * Δ) * r ≤ 1 - (1 - r) * a0 / (a0 + a1) := by
  have hr2 : r * (lam - 2 * Δ) ≤ Δ := by
    have : r * (lam - 2 * Δ) ≤ μ * r := by rw [hμ]; nlinarith
    linarith
  have hBB : B ^ 2 ≤ Δ ^ 2 := by
    rw [hB2, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left hr2 hΔ.le
  have hBle : B ≤ Δ := by
    by_contra h; push Not at h
    have : Δ ^ 2 < B ^ 2 := by nlinarith
    linarith
  have ht0 : 0 ≤ A - C + B := by rw [hACv]; nlinarith
  have ht3 : A - C + B ≤ 3 * Δ := by rw [hACv]; nlinarith
  have hK : (A - C + B) ^ 2 + B ^ 2 ≤ 10 * Δ ^ 2 := by
    have : (A - C + B) ^ 2 ≤ (3 * Δ) ^ 2 := pow_le_pow_left₀ ht0 ht3 2
    nlinarith
  have hkey' : B ^ 2 * (a0 + a1) ≤ 10 * Δ ^ 2 * a1 :=
    key.trans (mul_le_mul_of_nonneg_right hK ha1)
  have hB2' : lam * r * Δ / 2 ≤ B ^ 2 := by
    rw [hB2]
    have : lam / 2 ≤ lam - 2 * Δ := by linarith
    have hΔr : 0 ≤ Δ * r := by positivity
    nlinarith
  have h5 : lam * r * Δ / 2 * (a0 + a1) ≤ 10 * Δ ^ 2 * a1 :=
    (mul_le_mul_of_nonneg_right hB2' hN.le).trans hkey'
  have h6 : lam * r * (a0 + a1) ≤ 20 * Δ * a1 := by
    have : Δ * (lam * r * (a0 + a1)) ≤ Δ * (20 * Δ * a1) := by nlinarith
    exact le_of_mul_le_mul_left this hΔ
  rw [show 1 - (1 - r) * a0 / (a0 + a1) = (a1 + r * a0) / (a0 + a1) by field_simp; ring]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hN]
  have : 0 ≤ r * a0 := by positivity
  nlinarith
lemma top_eigvec_bound (A B C : ℝ) (hB0 : 0 ≤ B) (hAC0 : 0 < A - C) (hApos : 0 < A)
    (φ : Fin 3 → ℂ) (m : ℝ) (hφ0 : φ ≠ 0)
    (heig : (!![(A : ℂ), (B : ℂ), 0; (B : ℂ), (C : ℂ), 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ φ
      = (m : ℂ) • φ)
    (htop : ∀ x : Fin 3 → ℂ, (star x ⬝ᵥ ((!![(A : ℂ), (B : ℂ), 0; (B : ℂ), (C : ℂ), 0; 0, 0, 0] :
      Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x)).re ≤ m * (star x ⬝ᵥ x).re) :
    φ 2 = 0 ∧ 0 < (φ 0).re ^ 2 + (φ 0).im ^ 2 + ((φ 1).re ^ 2 + (φ 1).im ^ 2) ∧
      B ^ 2 * ((φ 0).re ^ 2 + (φ 0).im ^ 2 + ((φ 1).re ^ 2 + (φ 1).im ^ 2)) ≤
        ((A - C + B) ^ 2 + B ^ 2) * ((φ 1).re ^ 2 + (φ 1).im ^ 2) := by
  have hmA : A ≤ m := by
    have := htop ![1, 0, 0]
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using this
  have r0 := congrFun heig 0
  have r1 := congrFun heig 1
  have r2 := congrFun heig 2
  simp [mulVec, dotProduct, Fin.sum_univ_three] at r0 r1 r2
  have hφ2 : φ 2 = 0 := by
    rcases r2 with h | h
    · exfalso; have : (m : ℝ) = 0 := by exact_mod_cast h
      linarith
    · exact h
  have e0r := congrArg Complex.re r0
  have e0i := congrArg Complex.im r0
  have e1r := congrArg Complex.re r1
  have e1i := congrArg Complex.im r1
  simp [Complex.mul_re, Complex.mul_im] at e0r e0i e1r e1i
  have key := eig_bound A B C m (φ 0).re (φ 0).im (φ 1).re (φ 1).im hB0 hAC0 e0r e0i e1r e1i hmA
  refine ⟨hφ2, ?_, by linarith [key]⟩
  rcases lt_or_eq_of_le (add_nonneg (add_nonneg (sq_nonneg (φ 0).re) (sq_nonneg (φ 0).im))
    (add_nonneg (sq_nonneg (φ 1).re) (sq_nonneg (φ 1).im))) with h | h
  · exact h
  · exfalso; apply hφ0
    have h0 : (φ 0).re = 0 ∧ (φ 0).im = 0 ∧ (φ 1).re = 0 ∧ (φ 1).im = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (φ 0).re, sq_nonneg (φ 0).im,
        sq_nonneg (φ 1).re, sq_nonneg (φ 1).im]
    ext i; fin_cases i
    · exact Complex.ext h0.1 h0.2.1
    · exact Complex.ext h0.2.2.1 h0.2.2.2
    · exact hφ2
lemma fid_eq (p q : ℝ) (φ : Fin 3 → ℂ) (hφ2 : φ 2 = 0) :
    Complex.normSq (star φ ⬝ᵥ ψv p q) = p ^ 2 * ((φ 0).re ^ 2 + (φ 0).im ^ 2) ∧
      (star φ ⬝ᵥ φ).re = (φ 0).re ^ 2 + (φ 0).im ^ 2 + ((φ 1).re ^ 2 + (φ 1).im ^ 2) := by
  constructor
  · simp [dotProduct, Fin.sum_univ_three, hφ2, ψv, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im]
    ring
  · simp [dotProduct, Fin.sum_univ_three, hφ2, Complex.mul_re]
    ring
theorem davis_kahan_sharpness (lam Δ r : ℝ) (hlam : 0 < lam) (hΔ : 0 < Δ) (h4 : 4 * Δ ≤ lam)
    (hr : 0 < r) (hrμ : (lam - Δ) * r ≤ Δ) :
    ∃ (ψ : Fin 3 → ℂ) (ν Pr : Matrix (Fin 3) (Fin 3) ℂ),
      star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ Δ ≤ lam - ‖ν‖ ∧
      Prᴴ = Pr ∧ Pr * Pr = Pr ∧
      (star ((1 - Pr) *ᵥ ψ) ⬝ᵥ ((1 - Pr) *ᵥ ψ)).re = r ∧
      ∀ (φ : Fin 3 → ℂ) (m : ℝ), φ ≠ 0 →
        (Pr * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * Pr) *ᵥ φ = (m : ℂ) • φ →
        (∀ x : Fin 3 → ℂ, (star x ⬝ᵥ ((Pr * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * Pr) *ᵥ x)).re ≤
          m * (star x ⬝ᵥ x).re) →
        lam / (20 * Δ) * r ≤ 1 - Complex.normSq (star φ ⬝ᵥ ψ) / (star φ ⬝ᵥ φ).re := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = lam - Δ := ⟨_, rfl⟩
  rw [← hμ] at hrμ
  have hμ3 : 3 * Δ ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hr1 : r ≤ 1 := by nlinarith
  have hDμ : Δ / μ ≤ 1 := (div_le_one hμ0).2 (by linarith)
  have hDμ0 : 0 ≤ Δ / μ := by positivity
  obtain ⟨p, hp2, hp0⟩ : ∃ p : ℝ, p ^ 2 = 1 - r ∧ 0 ≤ p :=
    ⟨Real.sqrt (1 - r), Real.sq_sqrt (by linarith), Real.sqrt_nonneg _⟩
  obtain ⟨q, hq2, hq0⟩ : ∃ q : ℝ, q ^ 2 = r ∧ 0 ≤ q :=
    ⟨Real.sqrt r, Real.sq_sqrt hr.le, Real.sqrt_nonneg _⟩
  obtain ⟨c, hc2, hc0⟩ : ∃ c : ℝ, c ^ 2 = Δ / μ ∧ 0 ≤ c :=
    ⟨Real.sqrt (Δ / μ), Real.sq_sqrt hDμ0, Real.sqrt_nonneg _⟩
  obtain ⟨s, hs2, hs0⟩ : ∃ s : ℝ, s ^ 2 = 1 - Δ / μ ∧ 0 ≤ s :=
    ⟨Real.sqrt (1 - Δ / μ), Real.sq_sqrt (by linarith), Real.sqrt_nonneg _⟩
  have hpq : p ^ 2 + q ^ 2 = 1 := by rw [hp2, hq2]; ring
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc2, hs2]; ring
  have hνpsd : ((μ : ℂ) • vecMulVec (uv p q c s) (star (uv p q c s))).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast hμ0.le)
  have hνψ : star (ψv p q) ⬝ᵥ (((μ : ℂ) • vecMulVec (uv p q c s) (star (uv p q c s))) *ᵥ ψv p q) = 0 := by
    rw [smul_mulVec, vecMulVec_mulVec, u_perp]
    simp
  have hνn := nu_norm μ hμ0.le (uv p q c s) (u_norm p q c s hpq hcs)
  refine ⟨ψv p q, (μ : ℂ) • vecMulVec (uv p q c s) (star (uv p q c s)), Prm, ψ_norm p q hpq, hνpsd,
    hνψ, by linarith, Prm_herm, Prm_idem, by rw [residual, hq2], ?_⟩
  intro φ m hφ0 heig htop
  rw [M_eq] at heig htop
  set A := lam * p ^ 2 + μ * (c * q) ^ 2 with hA
  set B := μ * (c * q) * s with hB
  set C := μ * s ^ 2 with hC
  have hAv : A = lam * (1 - r) + Δ * r := by
    rw [hA, hp2, mul_pow, hc2, hq2]; field_simp
  have hCv : C = lam - 2 * Δ := by
    rw [hC, hs2]; field_simp; rw [hμ]; ring
  have hB0 : 0 ≤ B := by positivity
  have hB2 : B ^ 2 = Δ * r * (lam - 2 * Δ) := by
    rw [hB, mul_pow, mul_pow, mul_pow, hc2, hq2, hs2]; field_simp; rw [hμ]; ring
  have hACv : A - C = 2 * Δ - μ * r := by rw [hAv, hCv, hμ]; ring
  have hAC0 : 0 < A - C := by rw [hACv]; linarith
  have hApos : 0 < A := by rw [hAv]; nlinarith
  obtain ⟨hφ2, hNpos, key⟩ := top_eigvec_bound A B C hB0 hAC0 hApos φ m hφ0 heig htop
  obtain ⟨hfid, hN⟩ := fid_eq p q φ hφ2
  rw [hN, hfid, hp2]
  exact final_arith lam Δ r μ A B C _ _ hΔ h4 hr hμ hrμ hACv hB0 hB2 (by positivity) (by positivity)
    hNpos key
end QuantumOnePCA369.PauliPCA.SHPaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ (lam Δ r : ℝ), 0 < lam → 0 < Δ → 4 * Δ ≤ lam → 0 < r → (lam - Δ) * r ≤ Δ → ∃ (ψ : Fin 3 → ℂ) (ν Pr : Matrix (Fin 3) (Fin 3) ℂ), star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ Δ ≤ lam - ‖ν‖ ∧ Prᴴ = Pr ∧ Pr * Pr = Pr ∧ (star ((1 - Pr) *ᵥ ψ) ⬝ᵥ ((1 - Pr) *ᵥ ψ)).re = r ∧ ∀ (φ : Fin 3 → ℂ) (m : ℝ), φ ≠ 0 → (Pr * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * Pr) *ᵥ φ = (m : ℂ) • φ → (∀ x : Fin 3 → ℂ, (star x ⬝ᵥ ((Pr * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * Pr) *ᵥ x)).re ≤ m * (star x ⬝ᵥ x).re) → lam / (20 * Δ) * r ≤ 1 - Complex.normSq (star φ ⬝ᵥ ψ) / (star φ ⬝ᵥ φ).re := by
  intro lam Δ r h1 h2 h3 h4 h5
  exact QuantumOnePCA369.PauliPCA.SHPaux.davis_kahan_sharpness lam Δ r h1 h2 h3 h4 h5
