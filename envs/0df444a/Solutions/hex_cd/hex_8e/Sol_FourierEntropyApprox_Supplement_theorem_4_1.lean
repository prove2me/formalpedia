-- Prove2me | solution 1 for FourierEntropyApprox.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:28:00.133317+00:00
-- url     : https://prove2.me/submissions/b59a955f-1caa-43fc-8057-cbac5d10feec

import Mathlib
import Theorems.hex_0e.hex_dd.Thm_FourierEntropyApprox_fact_2_1

set_option autoImplicit false

open FourierEntropyApprox
open Complex.HadamardThreeLines
open scoped BigOperators

private theorem fourier_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Cube n → ℂ) (u : ι → ℂ) (s : Finset (Fin n)) :
    FourierEntropyApprox.fourierCoeff (∑ i, u i • g i) s = ∑ i, u i * FourierEntropyApprox.fourierCoeff (g i) s := by
  simp only [FourierEntropyApprox.fourierCoeff, avg, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem complex_gram {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]
    (G : ι → σ → ℂ) (p : ι → ℝ)
    (hG : ∀ i j, ∑ s, star (G i s) * G j s = if i = j then (p i : ℂ) else 0)
    (u : ι → ℂ) :
    ∑ s, ‖∑ i, u i * G i s‖ ^ 2 = ∑ i, p i * ‖u i‖ ^ 2 := by
  classical
  have h (c : ℂ) : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [← h]
  simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, (star (u i) * u j) * ∑ s, star (G i s) * G j s := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by
      simp_rw [hG, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem norm_affine_power {x : ℝ} (hx : 0 < x) (a b : ℝ) (z : ℂ) :
    ‖Complex.exp (↑(Real.log x) * ((a : ℂ) + (b : ℂ) * z))‖ = x ^ (a + b * z.re) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
  congr 1
  simp [Complex.mul_re, Complex.add_re]

private theorem exp_affine_bound (x a b : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖Complex.exp (↑(Real.log x) * ((a : ℂ) + (b : ℂ) * z))‖ ≤
      Real.exp (|Real.log x| * (|a| + |b|)) := by
  have hz' : |z.re| ≤ 1 := by
    rw [abs_of_nonneg hz.1]
    exact hz.2
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re]
  calc
    _ ≤ |Real.log x * (a + b * z.re)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      gcongr
      exact (abs_add_le ..).trans (by rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hz' (abs_nonneg b)])

private theorem interpolation {ι σ : Type*} [Fintype ι] [Fintype σ]
    (G : ι → σ → ℂ) (L p : ι → ℝ) (hL : ∀ i, L i = ∑ s, ‖G i s‖)
    (hp : ∀ i, 0 < p i) (hLp : ∀ i, 0 < L i)
    (hG : ∀ u : ι → ℂ, ∑ s, ‖∑ i, u i * G i s‖ ^ 2 = ∑ i, p i * ‖u i‖ ^ 2)
    (r : ℝ) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    ∑ s, ‖∑ i, G i s‖ ^ r ≤ ∑ i, L i ^ (2 - r) * p i ^ (r - 1) := by
  classical
  let w (s : σ) : ℂ := ∑ i, G i s
  let x (i : ι) := p i / L i
  have hx (i : ι) : 0 < x i := div_pos (hp i) (hLp i)
  let A := ∑ i, L i ^ (2 - r) * p i ^ (r - 1)
  let B := ∑ s, ‖w s‖ ^ r
  change B ≤ A
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hLp i).le _) (Real.rpow_nonneg (hp i).le _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => by positivity
  by_contra! hBA
  have hBpos : 0 < B := hA.trans_lt hBA
  let θ := 2 - 2 / r
  have hrpos : 0 < r := by linarith
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ hrpos).2 (by linarith))
    · dsimp [θ]; linarith [show 1 ≤ 2 / r from (le_div_iff₀ hrpos).2 (by simpa using hr')]
  have hθeq : r - 1 + (-r / 2) * θ = 0 := by dsimp [θ]; field_simp; ring
  have hθeq' : r / 2 * θ = r - 1 := by linarith
  let U (i : ι) (z : ℂ) :=
    Complex.exp (↑(Real.log (x i)) * (↑(r - 1) + ↑(-r / 2) * z))
  let V (s : σ) (z : ℂ) :=
    if w s = 0 then 0 else
      star (w s) / ↑‖w s‖ * Complex.exp (↑(Real.log ‖w s‖) * (0 + ↑(r / 2) * z))
  let T (z : ℂ) (s : σ) := ∑ i, U i z * G i s
  let F (z : ℂ) := ∑ s, V s z * T z s
  have hUn (i : ι) (z : ℂ) : ‖U i z‖ = x i ^ (r - 1 + (-r / 2) * z.re) :=
    norm_affine_power (hx i) _ _ _
  have hphase (s : σ) (hs : w s ≠ 0) : ‖star (w s) / (↑‖w s‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hs)]
  have hVn (s : σ) (z : ℂ) (hs : w s ≠ 0) : ‖V s z‖ = ‖w s‖ ^ (r / 2 * z.re) := by
    simp only [V, if_neg hs, norm_mul, hphase s hs, one_mul]
    simpa using norm_affine_power (norm_pos_iff.mpr hs) 0 (r / 2) z
  have hFdiff : Differentiable ℂ F := by
    apply Differentiable.fun_sum
    intro s _
    apply Differentiable.mul
    · by_cases hs : w s = 0
      · simp [V, hs]
      · simp only [V, if_neg hs]; fun_prop
    · dsimp [T, U]; fun_prop
  have hbdd : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ s, Real.exp (|Real.log ‖w s‖| * |r / 2|) *
      ∑ i, Real.exp (|Real.log (x i)| * (|r - 1| + |-r / 2|)) * ‖G i s‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun s _ => ?_
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_nonneg _)
    · by_cases hs : w s = 0
      · simp [V, hs]
      · simp only [V, if_neg hs, norm_mul, hphase s hs, one_mul]
        simpa using exp_affine_bound ‖w s‖ 0 (r / 2) hz
    · apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (exp_affine_bound (x i) (r - 1) (-r / 2) hz) (norm_nonneg _)
  have hxA (i : ι) : L i * x i ^ (r - 1) = L i ^ (2 - r) * p i ^ (r - 1) := by
    rw [show x i = p i / L i from rfl,
      Real.div_rpow (hp i).le (hLp i).le, div_eq_mul_inv, ← Real.rpow_neg (hLp i).le]
    calc
      _ = (L i ^ (1 : ℝ) * L i ^ (-(r - 1))) * p i ^ (r - 1) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add (hLp i), show 1 + -(r - 1) = 2 - r by ring]
  have hleft (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {0}) : ‖F z‖ ≤ A := by
    have hz0 : z.re = 0 := hz
    have hV0 (s : σ) : ‖V s z‖ ≤ 1 := by
      by_cases hs : w s = 0
      · simp [V, hs]
      · simp [hVn s z hs, hz0]
    calc
      ‖F z‖ ≤ ∑ s, ‖T z s‖ := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun s _ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hV0 s)
      _ ≤ ∑ s, ∑ i, ‖U i z‖ * ‖G i s‖ := Finset.sum_le_sum fun s _ => by
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => U i z * G i s)
      _ = A := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, ← hL, hUn, hz0, mul_zero, add_zero, mul_comm, hxA]
  have hright (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {1}) : ‖F z‖ ≤ √B * √A := by
    have hz1 : z.re = 1 := hz
    have hVsq : ∑ s, ‖V s z‖ ^ 2 = B := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : w s = 0
      · simp [V, hs, Real.zero_rpow hrpos.ne']
      · rw [hVn s z hs, hz1, mul_one, ← Real.rpow_mul_natCast (norm_nonneg _) _ 2]
        norm_num
    have hTsq : ∑ s, ‖T z s‖ ^ 2 = A := by
      rw [hG]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hUn, hz1, mul_one, ← Real.rpow_mul_natCast (hx i).le _ 2]
      norm_num
      rw [show (r - 1 + -r / 2) * 2 = r - 2 by ring, ← hxA]
      have he : x i ^ (r - 1) = x i ^ (r - 2) * x i := by
        calc
          _ = x i ^ ((r - 2) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add (hx i), Real.rpow_one]
      rw [he]
      rw [mul_left_comm, show L i * x i = p i from mul_div_cancel₀ _ (hLp i).ne']
      exact mul_comm _ _
    apply (norm_sum_le _ _).trans
    simpa only [norm_mul,hVsq,hTsq] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun s => ‖V s z‖) (fun s => ‖T z s‖)
  have hmid : F ↑θ = (B : ℂ) := by
    have hU (i : ι) : U i ↑θ = 1 := by
      simp only [U, ← Complex.ofReal_mul, ← Complex.ofReal_add, hθeq, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
    simp only [B, F, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [T, hU, one_mul]
    change V s ↑θ * w s = ↑(‖w s‖ ^ r)
    by_cases hs : w s = 0
    · simp [V, hs, Real.zero_rpow hrpos.ne']
    · have hw : 0 < ‖w s‖ := norm_pos_iff.mpr hs
      have hstar : star (w s) * w s = (↑(‖w s‖ ^ 2) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      simp only [V, if_neg hs, zero_add, ← Complex.ofReal_mul, hθeq',
        ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hw]
      calc
        _ = (star (w s) * w s) / ↑‖w s‖ * ↑(‖w s‖ ^ (r - 1)) := by ring
        _ = _ := by
          rw [hstar, ← Complex.ofReal_div, ← Complex.ofReal_mul, sq, mul_div_cancel_right₀ _ hw.ne',
            show ‖w s‖ * ‖w s‖ ^ (r - 1) = ‖w s‖ ^ r by
              nth_rewrite 1 [← Real.rpow_one ‖w s‖]
              rw [← Real.rpow_add hw, show 1 + (r - 1) = r by ring]]
  have hstrip : (θ : ℂ) ∈ verticalClosedStrip 0 1 := by simpa [verticalClosedStrip] using hθ
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hstrip hFdiff.diffContOnCl hbdd hleft hright
  rw [hmid, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hB] at hi
  have hhalf : θ / 2 < 1 := by linarith [hθ.2]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hB, ← Real.rpow_mul hA, ← mul_assoc, mul_comm (A ^ _ ) (B ^ _), mul_assoc,
    ← Real.rpow_add' hA (by linarith [hθ.2] : 1 - θ + (1 / 2) * θ ≠ 0),
    show 1 - θ + (1 / 2) * θ = 1 - θ / 2 by ring,
    show (1 / 2) * θ = θ / 2 by ring] at hi
  have hlt : B ^ (θ / 2) * A ^ (1 - θ / 2) < B := by
    calc
      _ < B ^ (θ / 2) * B ^ (1 - θ / 2) :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hA hBA (by linarith)) (Real.rpow_pos_of_pos hBpos _)
      _ = B := by rw [← Real.rpow_add hBpos, show θ / 2 + (1 - θ / 2) = 1 by ring, Real.rpow_one]
  exact (not_lt_of_ge hi) hlt

private theorem cubeInner_self {n : ℕ} (g : Cube n → ℂ) :
    cubeInner g g = (l2NormSq g : ℂ) := by
  simp only [cubeInner, avg, l2NormSq, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem solution (n m : ℕ) (f : Cube n → ℂ) (g : Fin m → Cube n → ℂ)
    (hf : f = ∑ i, g i) (hg : ∀ i, g i ≠ 0)
    (horth : ∀ i j, i ≠ j → cubeInner (g i) (g j) = 0) :
    (∀ r : ℝ, 1 ≤ r → r ≤ 2 →
      ∑ S : Finset (Fin n), ‖FourierEntropyApprox.fourierCoeff f S‖ ^ r ≤
        ∑ i, spectralNorm (g i) ^ (2 - r) * l2NormSq (g i) ^ (r - 1)) ∧
    ∑ S : Finset (Fin n), ‖FourierEntropyApprox.fourierCoeff f S‖ ^ (2 : ℝ) =
      ∑ i, spectralNorm (g i) ^ ((2 : ℝ) - 2) * l2NormSq (g i) ^ ((2 : ℝ) - 1) := by
  classical
  let G (i : Fin m) (s : Finset (Fin n)) := FourierEntropyApprox.fourierCoeff (g i) s
  let p (i : Fin m) := l2NormSq (g i)
  have hp (i : Fin m) : 0 < p i := by
    have hne : ∃ x, g i x ≠ 0 := by
      by_contra! h
      exact hg i (funext h)
    obtain ⟨x, hx⟩ := hne
    unfold p l2NormSq
    refine mul_pos (by positivity) ?_
    exact Finset.sum_pos' (fun y _ => sq_nonneg ‖g i y‖)
      ⟨x, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hx) _⟩
  have hdiag (i j : Fin m) : ∑ s, star (G i s) * G j s = if i = j then (p i : ℂ) else 0 := by
    rw [← fact_2_1]
    by_cases h : i = j
    · subst j; simpa [p] using cubeInner_self (g i)
    · simpa [h] using horth i j h
  have hL (i : Fin m) : 0 < spectralNorm (g i) := by
    by_contra! h
    have hz (s : Finset (Fin n)) : ‖G i s‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      exact (Finset.single_le_sum (f := fun s => ‖G i s‖) (fun x _ => norm_nonneg _)
        (Finset.mem_univ s)).trans h
    have hi := hdiag i i
    simp [norm_eq_zero.mp (hz _)] at hi
    exact (hp i).ne' (Complex.ofReal_eq_zero.mp hi.symm)
  have hcoeff (s : Finset (Fin n)) : FourierEntropyApprox.fourierCoeff f s = ∑ i, G i s := by
    rw [hf]
    simpa [G] using fourier_sum g (fun _ => 1) s
  constructor
  · intro r hr hr'
    simp_rw [hcoeff]
    exact interpolation G (fun i => spectralNorm (g i)) p (fun _ => rfl) hp hL
      (complex_gram G p hdiag) r hr hr'
  · simp_rw [hcoeff, sub_self, Real.rpow_zero, one_mul, sub_eq_add_neg (2 : ℝ),
      show (2 : ℝ) + -1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    simpa using complex_gram G p hdiag (fun _ => 1)
