-- Prove2me | solution 1 for KMPMixing.remark_4_3
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-02T15:02:02.673265+00:00
-- url     : https://prove2.me/submissions/68dbcf34-991f-4a9b-b2e6-91d5cb015b93

import Mathlib
import Definitions.hex_ea.hex_4e.Def_KMPMixing_labeledChain
import Definitions.hex_67.hex_24.Def_KMPMixing_auxMatrix
open MarkovMixing

open KMPMixing

private theorem count_pair_of_admissible {d t : ℕ} {i j : Fin d} (hij : i ≠ j)
    (x y : Fin t → Fin d)
    (hmem : ∀ ℓ, (x ℓ = i ∨ x ℓ = j) ↔ (y ℓ = i ∨ y ℓ = j)) :
    count y i + count y j = count x i + count x j := by
  have pair (z : Fin t → Fin d) : count z i + count z j =
      (Finset.univ.filter fun ℓ => z ℓ = i ∨ z ℓ = j).card := by
    unfold count
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr fun _ _ hi hj => hij (hi.symm.trans hj)
  rw [pair, pair]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (hmem ℓ).symm)

private theorem aux_prod_of_admissible {d t : ℕ} {i j : Fin d} (hij : i ≠ j)
    (x y : Fin t → Fin d)
    (hmem : ∀ ℓ, (x ℓ = i ∨ x ℓ = j) ↔ (y ℓ = i ∨ y ℓ = j))
    (hfix : ∀ ℓ, ¬ (x ℓ = i ∨ x ℓ = j) → y ℓ = x ℓ) (p : ℝ) :
    (∏ ℓ, auxMatrix i j p (x ℓ) (y ℓ)) = p ^ count y i * (1 - p) ^ count y j := by
  calc
    _ = ∏ ℓ, (if y ℓ = i then p else 1) * (if y ℓ = j then 1 - p else 1) := by
      apply Finset.prod_congr rfl
      intro ℓ _
      by_cases hx : x ℓ = i ∨ x ℓ = j
      · rcases (hmem ℓ).mp hx with hy | hy
        · simp [auxMatrix, hx, hy, hij]
        · simp [auxMatrix, hx, hy, Ne.symm hij]
      · have hy := (hmem ℓ).not.mp hx
        have hyi : y ℓ ≠ i := fun hi => hy (Or.inl hi)
        have hyj : y ℓ ≠ j := fun hj => hy (Or.inr hj)
        simp only [auxMatrix, if_neg hx, if_pos (hfix ℓ hx).symm,
          if_neg hyi, if_neg hyj, mul_one]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp only [← Finset.prod_filter, Finset.prod_const, count]

private theorem prod_aux_eq_zero {d t : ℕ} (i j : Fin d) (x y : Fin t → Fin d)
    (h : ¬ ((∀ ℓ, (x ℓ = i ∨ x ℓ = j) ↔ (y ℓ = i ∨ y ℓ = j)) ∧
      (∀ ℓ, ¬ (x ℓ = i ∨ x ℓ = j) → y ℓ = x ℓ))) (p : ℝ) :
    ∏ ℓ, auxMatrix i j p (x ℓ) (y ℓ) = 0 := by
  classical
  by_contra hn
  have hnℓ (ℓ : Fin t) : auxMatrix i j p (x ℓ) (y ℓ) ≠ 0 := by
    intro hz
    exact hn (Finset.prod_eq_zero (Finset.mem_univ ℓ) hz)
  apply h
  constructor
  · intro ℓ
    by_cases hx : x ℓ = i ∨ x ℓ = j
    · refine iff_of_true hx ?_
      by_contra hy
      have hyi : y ℓ ≠ i := fun hi => hy (Or.inl hi)
      have hyj : y ℓ ≠ j := fun hj => hy (Or.inr hj)
      exact hnℓ ℓ (by simp only [auxMatrix, if_pos hx, if_neg hyi, if_neg hyj])
    · have he : x ℓ = y ℓ := by
        by_contra hne
        exact hnℓ ℓ (by simp [auxMatrix, hx, hne])
      rw [he]
  · intro ℓ hx
    by_contra hne
    exact hnℓ ℓ (by simp [auxMatrix, hx, Ne.symm hne])

private theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ p : ℝ in 0..1, p ^ a * (1 - p) ^ b) =
      1 / (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ)) := by
  have hpos (k : ℕ) : 0 < ((k : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (hpos a) (hpos b)
  have hadd : (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [hadd, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h
  have hβ : (a.factorial : ℝ) * b.factorial =
      ((a + b + 1).factorial : ℝ) * (∫ p : ℝ in 0..1, p ^ a * (1 - p) ^ b) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← intervalIntegral.integral_ofReal]
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
      using h
  have hchoose : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa [Nat.add_comm, Nat.mul_right_comm] using Nat.add_choose_mul_factorial_mul_factorial b a
  rw [Nat.factorial_succ, ← hchoose] at hβ
  push_cast at hβ
  have hden : (((a + b + 1 : ℕ) : ℝ) * ((a + b).choose a : ℝ)) ≠ 0 := by
    apply mul_ne_zero
    · positivity
    · exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  apply (eq_div_iff hden).2
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)) : (a.factorial : ℝ) * b.factorial ≠ 0)
  push_cast
  linear_combination -hβ

private theorem labeledEdgeKernel_eq_integral {d t : ℕ} {i j : Fin d} (hij : i ≠ j)
    (x y : Fin t → Fin d) :
    labeledEdgeKernel i j x y = ∫ p in (0 : ℝ)..1, ∏ ℓ, auxMatrix i j p (x ℓ) (y ℓ) := by
  classical
  unfold labeledEdgeKernel
  split_ifs with h
  · calc
      _ = 1 / (((count y i + count y j + 1 : ℕ) : ℝ) *
          ((count y i + count y j).choose (count y i) : ℝ)) := by
            rw [count_pair_of_admissible hij x y h.1]
            simp only [Nat.cast_add, Nat.cast_one]
      _ = ∫ p in (0 : ℝ)..1, p ^ count y i * (1 - p) ^ count y j :=
        (integral_pow_mul_one_sub_pow _ _).symm
      _ = _ := intervalIntegral.integral_congr fun p _ =>
        (aux_prod_of_admissible hij x y h.1 h.2 p).symm
  · calc
      (0 : ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_zero.symm
      _ = _ := intervalIntegral.integral_congr fun p _ => (prod_aux_eq_zero i j x y h p).symm

/-- **Remark 4.3** (arXiv:2609.38044, p.19 (PDF p.21); with Observation 4.1, p.18). Let `A` be the
random row-stochastic matrix of Eq. (8) built from a uniformly random edge `e = {i, j} ∈ E` and an
independent `p ∼ Unif[0, 1]`. The transition matrix of the labeled chain is
`M^{(t,G)}_LKMP = E_{e,p}[A^{⊗t}]`, i.e. for all `x, y ∈ Ω_G`,
`M_LKMP(x, y) = (1/|E|) Σ_{e ∈ E} ∫_0^1 ∏_{ℓ=1}^t A_{e,p}(x_ℓ, y_ℓ) dp`.

**Formalization Note** `A^{⊗t}(x, y) = ∏_ℓ A(x_ℓ, y_ℓ)`. The standing assumptions of §4
(Definition 4.2: `G` connected on `d` vertices, `t` positive) are hypotheses, with `d ≥ 2`. -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (hG : G.Connected) (t : ℕ) (ht : 0 < t) (x y : Fin t → Fin d) :
    labeledChain G t x y =
      ((edgePairs G).card : ℝ)⁻¹ *
        ∑ e ∈ edgePairs G, ∫ p in (0 : ℝ)..1, ∏ ℓ, auxMatrix e.1 e.2 p (x ℓ) (y ℓ) := by
  classical
  simp only [labeledChain, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  apply congrArg (((edgePairs G).card : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro e he
  have hij : e.1 < e.2 := (Finset.mem_filter.mp he).2.1
  exact labeledEdgeKernel_eq_integral hij.ne x y
