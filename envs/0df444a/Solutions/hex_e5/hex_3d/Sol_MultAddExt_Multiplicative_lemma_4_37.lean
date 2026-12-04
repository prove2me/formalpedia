-- Prove2me | solution 1 for MultAddExt.Multiplicative.lemma_4_37
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:45:35.660247+00:00
-- url     : https://prove2.me/submissions/79b6f5a9-4eb4-4cfa-86e1-7f1c5cefc2d2

import Mathlib
import Definitions.hex_ef.hex_a3.Def_MultAddExt_Multiplicative_FinDist
import Definitions.hex_9e.hex_d7.Def_MultAddExt_Multiplicative_FieldCircuits


open MultAddExt.Multiplicative

/-- For `t ≠ t'`, `(u, v) ↦ (L(t), L(t'))` is a bijection of `(F^d)²`. -/
lemma mae437_pair_sum {F : Type*} [Fintype F] [Field F] {d : ℕ} (t t' : F) (h : t ≠ t')
    (g : (Fin d → F) → (Fin d → F) → ℝ) :
    ∑ uv : (Fin d → F) × (Fin d → F), g (line uv.1 uv.2 t) (line uv.1 uv.2 t') =
      ∑ ww : (Fin d → F) × (Fin d → F), g ww.1 ww.2 := by
  have hne : t' - t ≠ 0 := sub_ne_zero.2 h.symm
  let e : ((Fin d → F) × (Fin d → F)) ≃ ((Fin d → F) × (Fin d → F)) :=
    { toFun := fun uv => (line uv.1 uv.2 t, line uv.1 uv.2 t')
      invFun := fun ww => (ww.1 - (t * (t' - t)⁻¹) • (ww.2 - ww.1),
        ww.1 + ((1 - t) * (t' - t)⁻¹) • (ww.2 - ww.1))
      left_inv := by
        rintro ⟨u, v⟩
        ext i <;> simp [line] <;> field_simp <;> ring
      right_inv := by
        rintro ⟨w, w'⟩
        ext i <;> simp [line] <;> field_simp <;> ring }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem solution {F : Type*} [Fintype F] [Field F] (d : ℕ) (A : (Fin d → F) → ℝ)
    (hA : ∀ w, 0 ≤ A w ∧ A w ≤ 1) (τ : ℝ) (hτ : 0 < τ) :
    MultAddExt.Multiplicative.randLineProb (fun u v => τ < |(∑ t, A (MultAddExt.Multiplicative.line u v t)) / (Fintype.card F : ℝ) -
        (∑ w, A w) / (Fintype.card (Fin d → F) : ℝ)|) ≤
      1 / (4 * (Fintype.card F : ℝ) * τ ^ 2) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  set N : ℝ := (Fintype.card (Fin d → F) : ℝ) with hNdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set μ : ℝ := (∑ w, A w) / N with hμ
  set B : (Fin d → F) → ℝ := fun w => A w - μ with hBdef
  have hdev : ∀ u v : Fin d → F,
      (∑ t, A (line u v t)) / q - μ = (∑ t, B (line u v t)) / q := by
    intro u v
    simp only [hBdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hqdef]; field_simp
  have hBsum : ∑ w, B w = 0 := by
    simp only [hBdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hNdef, hμ]; field_simp; ring
  have hB2 : ∑ w, B w ^ 2 ≤ N / 4 := by
    have hpt : ∀ w, B w ^ 2 ≤ A w - 2 * μ * A w + μ ^ 2 := by
      intro w; have := hA w; simp only [hBdef]; nlinarith
    calc ∑ w, B w ^ 2 ≤ ∑ w, (A w - 2 * μ * A w + μ ^ 2) := Finset.sum_le_sum (fun w _ => hpt w)
      _ = N * (μ - μ ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hNdef]
        have : ∑ w, A w = N * μ := by rw [hμ]; field_simp
        rw [this]; ring
      _ ≤ N / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
  have hpair : ∀ t t' : F, ∑ uv : (Fin d → F) × (Fin d → F),
      B (line uv.1 uv.2 t) * B (line uv.1 uv.2 t') = if t = t' then N * ∑ w, B w ^ 2 else 0 := by
    intro t t'
    split_ifs with htt
    · subst htt
      have h1 : t ≠ t + 1 := by intro h; simpa using congrArg (· - t) h
      rw [mae437_pair_sum t (t + 1) h1 (fun w _ => B w * B w), Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
      rw [← Finset.mul_sum]
    · rw [mae437_pair_sum t t' htt (fun w w' => B w * B w'), Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hBsum, zero_mul]
  have hsq : ∑ uv : (Fin d → F) × (Fin d → F), (∑ t, B (line uv.1 uv.2 t)) ^ 2 =
      q * (N * ∑ w, B w ^ 2) := by
    calc ∑ uv : (Fin d → F) × (Fin d → F), (∑ t, B (line uv.1 uv.2 t)) ^ 2
        = ∑ uv : (Fin d → F) × (Fin d → F), ∑ t, ∑ t',
            B (line uv.1 uv.2 t) * B (line uv.1 uv.2 t') := by simp_rw [sq, Finset.sum_mul_sum]
      _ = ∑ t, ∑ t', ∑ uv : (Fin d → F) × (Fin d → F),
            B (line uv.1 uv.2 t) * B (line uv.1 uv.2 t') := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun t _ => ?_); rw [Finset.sum_comm]
      _ = q * (N * ∑ w, B w ^ 2) := by
          simp_rw [hpair]; simp [Finset.sum_ite_eq, ← hqdef]
  -- Markov on the square
  have hcard : (Fintype.card ((Fin d → F) × (Fin d → F)) : ℝ) = N * N := by
    rw [Fintype.card_prod]; push_cast; rfl
  unfold randLineProb probEvent uniform
  rw [hcard]
  set c : ℝ := 1 / (N * N) / (q * τ) ^ 2 with hc
  have hterm : ∀ uv : (Fin d → F) × (Fin d → F),
      (if uv ∈ {uv : (Fin d → F) × (Fin d → F) | τ < |(∑ t, A (line uv.1 uv.2 t)) / q -
        (∑ w, A w) / N|} then 1 / (N * N) else 0) ≤ c * (∑ t, B (line uv.1 uv.2 t)) ^ 2 := by
    intro uv
    have hc0 : 0 ≤ c := by positivity
    split_ifs with hmem
    · simp only [Set.mem_ofPred_eq] at hmem
      rw [← hμ, hdev, abs_div, abs_of_pos hq, lt_div_iff₀ hq] at hmem
      have h2 : (q * τ) ^ 2 ≤ (∑ t, B (line uv.1 uv.2 t)) ^ 2 := by
        rw [← sq_abs (∑ t, B (line uv.1 uv.2 t))]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [hc, div_mul_eq_mul_div]
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ 1 / (N * N) := by positivity
      nlinarith
    · positivity
  calc _ ≤ ∑ uv : (Fin d → F) × (Fin d → F), c * (∑ t, B (line uv.1 uv.2 t)) ^ 2 :=
        Finset.sum_le_sum (fun uv _ => hterm uv)
    _ = c * (q * (N * ∑ w, B w ^ 2)) := by rw [← Finset.mul_sum, hsq]
    _ ≤ c * (q * (N * (N / 4))) := by
        have : 0 ≤ c := by positivity
        gcongr
    _ = 1 / (4 * q * τ ^ 2) := by rw [hc]; field_simp
