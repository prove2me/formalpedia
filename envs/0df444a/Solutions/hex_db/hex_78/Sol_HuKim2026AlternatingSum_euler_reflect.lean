-- Prove2me | solution 1 for HuKim2026AlternatingSum.euler_reflect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:01:22.340921+00:00
-- url     : https://prove2.me/submissions/4db9773e-c75c-4909-bd4c-7df0492d12e9

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

open HuKim2026AlternatingSum Polynomial Finset Filter Topology

lemma delta_C (c : ℚ) : delta (C c) = 0 := by simp [delta, shift]

lemma natDegree_delta_le (p : ℚ[X]) (n : ℕ) (h : p.natDegree ≤ n + 1) : (delta p).natDegree ≤ n := by
  by_cases hp : p.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hp
    obtain ⟨c, rfl⟩ := hp
    simp [delta_C]
  · unfold delta shift
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have hX1 : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
    have hX1' : (X + 1 : ℚ[X]).leadingCoeff = 1 := by
      have := monic_X_add_C (1:ℚ); simpa using this.leadingCoeff
    have hnd : (p.comp (X + 1)).natDegree = p.natDegree := by
      rw [natDegree_comp, hX1]; simp
    have hlc : (p.comp (X + 1)).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [hX1]; simp), hX1']; simp
    have hc0 : p.comp (X + 1) ≠ 0 := by
      intro h0; rw [h0] at hnd; simp at hnd; exact hp hnd.symm
    have hdeg : (p.comp (X + 1)).degree = p.degree := by
      rw [degree_eq_natDegree hp0, degree_eq_natDegree hc0, hnd]
    have := degree_sub_lt hdeg hc0 hlc
    by_cases hz : p.comp (X + 1) - p = 0
    · simp [hz]
    · rw [degree_eq_natDegree hz, hdeg, degree_eq_natDegree hp0] at this
      have : (p.comp (X + 1) - p).natDegree < p.natDegree := by exact_mod_cast this
      omega

lemma iter_delta_zero (n : ℕ) : ∀ p : ℚ[X], p.natDegree ≤ n → delta^[n+1] p = 0 := by
  induction n with
  | zero =>
    intro p hp
    rw [eq_C_of_natDegree_le_zero hp]
    simp [delta_C]
  | succ n ih =>
    intro p hp
    rw [Function.iterate_succ]
    exact ih _ (natDegree_delta_le p n hp)

lemma shift_eq (g : ℚ[X]) : shift g = g + delta g := by simp [delta]

lemma avgInv_companion (f : ℚ[X]) : avgInv f + shift (avgInv f) = C 2 * f := by
  set n := f.natDegree
  have hz := iter_delta_zero n f le_rfl
  have hshift : ∀ p q : ℚ[X], shift (p + q) = shift p + shift q := by intro p q; simp [shift]
  have hdl : ∀ (c : ℚ) (p : ℚ[X]), delta (C c * p) = C c * delta p := by
    intro c p; simp [delta, shift, mul_sub]
  have hsum : ∀ s : Finset ℕ, ∀ F : ℕ → ℚ[X], delta (∑ k ∈ s, F k) = ∑ k ∈ s, delta (F k) := by
    intro s F; induction s using Finset.induction_on with
    | empty => simp [delta, shift]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; simp [delta, shift]; ring
  have hit : ∀ k, delta (delta^[k] f) = delta^[k+1] f := by
    intro k; rw [Function.iterate_succ_apply']
  rw [shift_eq]
  have : avgInv f + (avgInv f + delta (avgInv f)) = C 2 * f := by
    unfold avgInv
    rw [hsum]
    simp only [hdl, hit]
    have hA := Finset.sum_range_succ' (fun k => C ((-1/2:ℚ)^k) * delta^[k] f) n
    have hB := Finset.sum_range_succ (fun k => C ((-1/2:ℚ)^k) * delta^[k+1] f) n
    simp only [Function.iterate_zero, id, pow_zero, map_one, one_mul] at hA
    rw [hz, mul_zero, add_zero] at hB
    have hn : f.natDegree = n := rfl
    rw [hn, hA, hB]
    have key : ∑ k ∈ range n, (C (2:ℚ) * (C ((-1/2:ℚ)^(k+1)) * delta^[k+1] f) + C ((-1/2:ℚ)^k) * delta^[k+1] f) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have : C (2:ℚ) * C ((-1/2:ℚ)^(k+1)) + C ((-1/2:ℚ)^k) = 0 := by
        rw [← C_mul, ← C_add]
        have : (2:ℚ) * ((-1/2:ℚ)^(k+1)) + (-1/2:ℚ)^k = 0 := by ring
        rw [this]; simp
      calc _ = (C (2:ℚ) * C ((-1/2:ℚ)^(k+1)) + C ((-1/2:ℚ)^k)) * delta^[k+1] f := by ring
        _ = 0 := by rw [this, zero_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at key
    have e2 : C (2:ℚ) = (2:ℚ[X]) := map_ofNat C 2
    rw [e2] at key ⊢
    linear_combination key
  exact this

lemma coeff_delta_top (h : ℚ[X]) : (delta h).coeff h.natDegree = 0 := by
  rcases Nat.eq_zero_or_pos h.natDegree with h0 | hpos
  · rw [Polynomial.natDegree_eq_zero] at h0
    obtain ⟨c, rfl⟩ := h0
    simp [delta_C]
  · apply coeff_eq_zero_of_natDegree_lt
    have := natDegree_delta_le h (h.natDegree - 1) (by omega)
    omega

theorem existsU (f : ℚ[X]) : ∃! g : ℚ[X], g + shift g = C 2 * f := by
  refine ⟨avgInv f, avgInv_companion f, ?_⟩
  intro g hg
  have hd : (g - avgInv f) + shift (g - avgInv f) = 0 := by
    have h2 := avgInv_companion f
    have : shift (g - avgInv f) = shift g - shift (avgInv f) := by simp [shift]
    rw [this]; linear_combination hg - h2
  by_contra hne
  have hne' : g - avgInv f ≠ 0 := sub_ne_zero.mpr hne
  set h := g - avgInv f with hh
  have hs : shift h = h + delta h := shift_eq h
  have hc := congrArg (fun p => p.coeff h.natDegree) hd
  simp only [hs, coeff_add, coeff_zero, coeff_delta_top] at hc
  have : h.coeff h.natDegree ≠ 0 := by simpa using hne'
  apply this
  linarith

lemma companion_eval (f : ℚ[X]) (x : ℚ) :
    (avgInv f).eval x + (avgInv f).eval (x + 1) = 2 * f.eval x := by
  have h := congrArg (Polynomial.eval x) (avgInv_companion f)
  simpa [shift] using h

theorem solution (r : ℕ) (a : ℚ) : (euler r).eval (1 - a) = (-1) ^ r * (euler r).eval a := by
  have h3 : (euler r) = avgInv (X ^ r) := rfl
  rw [h3]
  set g := avgInv (X ^ r) with hg
  set q : ℚ[X] := C ((-1 : ℚ) ^ r) * g.comp (C 1 - X) with hq
  have hq1 : q + shift q = C 2 * X ^ r := by
    apply Polynomial.funext
    intro x
    have h1 := companion_eval (X ^ r) (-x)
    rw [← hg] at h1
    have h2 : (-1 : ℚ) ^ r * (-x) ^ r = x ^ r := by
      rw [neg_pow x r, ← mul_assoc, ← mul_pow]; norm_num
    have e2 : (-x) + 1 = 1 - x := by ring
    rw [e2] at h1
    simp only [eval_pow, eval_X] at h1
    have e : (1 : ℚ) - (x + 1) = -x := by ring
    simp only [hq, shift, eval_add, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_pow, comp_C, comp_X,
      eval_one]
    rw [e]
    linear_combination (-1 : ℚ) ^ r * h1 + 2 * h2
  have := (existsU (X ^ r)).unique hq1 (avgInv_companion (X ^ r))
  have h5 := congrArg (Polynomial.eval a) this
  simp only [hq, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X] at h5
  have hr : ((-1 : ℚ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  rw [← hg] at h5
  linear_combination (-1 : ℚ) ^ r * h5 - (eval (1 - a) g) * hr
