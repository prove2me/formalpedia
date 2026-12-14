-- Prove2me | solution 1 for QuantumStateIdentity321.Schur.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:30:02.374329+00:00
-- url     : https://prove2.me/submissions/e969046b-934d-4b0a-a2f4-4329f3c72f8a

import Definitions.hex_c6.hex_3b.Def_QuantumStateIdentity321_Schur_Model

/-!
# Lemma 3.1 (geometric witness lemma)

For unit vectors `u, v, w` of a complex inner product space,
`‖⟪u, w⟫‖² + ‖⟪v, w⟫‖² ≤ 1 + ‖⟪u, v⟫‖`.  Applied to `ψ a, ψ b, ψ r` this bounds the sum of the two
fidelities `F_ar + F_br` by `1 + √ε`, and the minimum of two numbers is at most half their sum.
-/

open QuantumStateIdentity321.Schur

/-- For unit vectors `u v w` of a complex inner product space,
`‖⟪u, w⟫‖² + ‖⟪v, w⟫‖² ≤ 1 + ‖⟪u, v⟫‖`.

Proof: with `x = ⟪u, w⟫`, `y = ⟪v, w⟫` and `z = x • u + y • v` one has
`⟪z, w⟫ = ‖x‖² + ‖y‖²`, so Cauchy–Schwarz gives `‖x‖² + ‖y‖² ≤ ‖z‖`, while
`‖z‖² ≤ ‖x‖² + 2 ‖x‖ ‖y‖ ‖⟪u, v⟫‖ + ‖y‖² ≤ (‖x‖² + ‖y‖²) (1 + ‖⟪u, v⟫‖)`. -/
private theorem sum_sq_overlaps_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖inner ℂ u w‖ ^ 2 + ‖inner ℂ v w‖ ^ 2 ≤ 1 + ‖inner ℂ u v‖ := by
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = inner ℂ u w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = inner ℂ v w := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = inner ℂ u v := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hc]
  have hk : 0 ≤ ‖c‖ := norm_nonneg c
  have hS : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Step 1: pairing the test vector `z = x • u + y • v` with `w` gives `‖x‖² + ‖y‖²`.
  have h1 : inner ℂ (x • u + y • v) w = ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, ← hx, ← hy,
      Complex.conj_mul', Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_pow]
  -- Step 2: Cauchy–Schwarz for `z` and the unit vector `w`.
  have h2 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖x • u + y • v‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (x • u + y • v) w
    rw [h1, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hS] at hcs
    exact hcs
  -- Step 3: the squared norm of `z`; the cross term is at most `‖x‖ ‖y‖ ‖c‖`.
  have h3 : ‖x • u + y • v‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * (‖x‖ * ‖y‖ * ‖c‖) + ‖y‖ ^ 2 := by
    have hre : RCLike.re (inner ℂ (x • u) (y • v)) ≤ ‖x‖ * ‖y‖ * ‖c‖ := by
      calc RCLike.re (inner ℂ (x • u) (y • v))
          ≤ ‖inner ℂ (x • u) (y • v)‖ := RCLike.re_le_norm _
        _ = ‖x‖ * ‖y‖ * ‖c‖ := by
          rw [inner_smul_left, inner_smul_right, ← hc, norm_mul, norm_mul, RCLike.norm_conj,
            mul_assoc]
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hu, hv, mul_one, mul_one]
    linarith
  -- Step 4: `S² ≤ ‖z‖² ≤ S + 2 ‖x‖ ‖y‖ ‖c‖ ≤ S (1 + ‖c‖)` for `S = ‖x‖² + ‖y‖²`.
  have h4 : (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2)
      ≤ ‖x • u + y • v‖ * ‖x • u + y • v‖ := mul_self_le_mul_self hS h2
  have h5 : 2 * (‖x‖ * ‖y‖ * ‖c‖) ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖c‖ := by
    have h := mul_nonneg (sq_nonneg (‖x‖ - ‖y‖)) hk
    linarith
  have h6 : (‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2)
      ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) * (1 + ‖c‖) := by
    linarith
  -- Step 5: cancel the factor `S`.
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]
    linarith
  · exact le_of_mul_le_mul_left h6 hpos

theorem solution {n d : ℕ} (ψ : Fin n → State d) (hψ : ∀ i, ‖ψ i‖ = 1) (ε : ℝ)
    (a b : Fin n) (hab : a ≠ b) (hF : fidelity (ψ a) (ψ b) ≤ ε) :
    ∀ r : Fin n, r ≠ a → r ≠ b →
      min (fidelity (ψ a) (ψ r)) (fidelity (ψ b) (ψ r)) ≤ (1 + Real.sqrt ε) / 2 := by
  intro r _ _
  -- `F_ar + F_br ≤ 1 + |⟨ψ_a, ψ_b⟩|`
  have hcore := sum_sq_overlaps_le (ψ a) (ψ b) (ψ r) (hψ a) (hψ b) (hψ r)
  -- `|⟨ψ_a, ψ_b⟩| = √F_ab ≤ √ε`
  have hk : ‖inner ℂ (ψ a) (ψ b)‖ ≤ Real.sqrt ε := by
    have h := Real.sqrt_le_sqrt hF
    unfold fidelity at h
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have e1 : fidelity (ψ a) (ψ r) = ‖inner ℂ (ψ a) (ψ r)‖ ^ 2 := by
    unfold fidelity
    exact Complex.normSq_eq_norm_sq _
  have e2 : fidelity (ψ b) (ψ r) = ‖inner ℂ (ψ b) (ψ r)‖ ^ 2 := by
    unfold fidelity
    exact Complex.normSq_eq_norm_sq _
  -- the minimum of two numbers is at most half their sum
  rcases le_total (fidelity (ψ a) (ψ r)) (fidelity (ψ b) (ψ r)) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith
