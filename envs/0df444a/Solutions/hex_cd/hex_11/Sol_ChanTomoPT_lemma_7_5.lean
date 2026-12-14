-- Prove2me | solution 1 for ChanTomoPT.lemma_7_5
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:50:15.857893+00:00
-- url     : https://prove2.me/submissions/c0e920d7-e7be-4a92-b831-273c4245af00

import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

theorem w14_ChanTomoPT_lemma_7_5_gen (d1 d2 r : ℕ) {T : Type} [Fintype T] [DecidableEq T]
    (a : T → Fin d1) (b : T → Fin d2) (g : T → Fin r) (c : T → ℝ)
    (h1 : ∀ t t', a t = a t' → b t = b t' → t = t')
    (h2 : ∀ t t', g t = g t' → b t = b t' → t = t')
    (h3 : ∀ x, ∑ t, (if a t = x then c t ^ 2 else 0) = 1)
    (h4 : ∀ i, ∑ t, (if g t = i then c t ^ 2 else 0) ≤ 2 * (d1 : ℝ) / r) :
    ∃ K : Fin r → Matrix (Fin d2) (Fin d1) ℂ,
      (∀ i j, i ≠ j → Matrix.trace ((K i)ᴴ * K j) = 0) ∧
      (∀ i, (Matrix.trace ((K i)ᴴ * K i)).re ≤ 2 * (d1 : ℝ) / r) ∧
      ∑ i, (K i)ᴴ * K i = 1 := by
  let K : Fin r → Matrix (Fin d2) (Fin d1) ℂ := fun i =>
    Matrix.of fun y x => ∑ t, if g t = i ∧ b t = y ∧ a t = x then (c t : ℂ) else 0
  have H : ∀ i j x x', ((K i)ᴴ * K j) x x' = ∑ t, ∑ t',
      if g t = i ∧ g t' = j ∧ b t = b t' ∧ a t = x ∧ a t' = x' then ((c t : ℂ) * c t') else 0 := by
    intro i j x x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply, star_sum,
      apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.sum_eq_single (b t)]
    · by_cases hc : g t = i ∧ g t' = j ∧ b t = b t' ∧ a t = x ∧ a t' = x'
      · obtain ⟨e1, e2, e3, e4, e5⟩ := hc
        simp [e1, e2, e3.symm, e4, e5]
      · rw [if_neg hc]
        by_cases q1 : g t = i ∧ b t = b t ∧ a t = x
        · by_cases q2 : g t' = j ∧ b t' = b t ∧ a t' = x'
          · exact absurd ⟨q1.1, q2.1, q2.2.1.symm, q1.2.2, q2.2.2⟩ hc
          · rw [if_neg q2, mul_zero]
        · rw [if_neg q1, zero_mul]
    · intro y _ hy
      have : ¬ (g t = i ∧ b t = y ∧ a t = x) := fun q => hy q.2.1.symm
      rw [if_neg this, zero_mul]
    · intro q; exact absurd (Finset.mem_univ _) q
  have HT : ∀ i j, Matrix.trace ((K i)ᴴ * K j) =
      if i = j then ((∑ t, (if g t = i then c t ^ 2 else 0) : ℝ) : ℂ) else 0 := by
    intro i j
    simp only [Matrix.trace, Matrix.diag_apply, H]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single t]
      · rw [Finset.sum_eq_single (a t)]
        · by_cases q : g t = i
          · simp [q, sq]
          · simp [q]
        · intro x _ hx
          have : ¬ (g t = i ∧ g t = i ∧ b t = b t ∧ a t = x ∧ a t = x) := fun q => hx q.2.2.2.1.symm
          rw [if_neg this]
        · intro q; exact absurd (Finset.mem_univ _) q
      · intro t' _ ht'
        refine Finset.sum_eq_zero fun x _ => ?_
        have : ¬ (g t = i ∧ g t' = i ∧ b t = b t' ∧ a t = x ∧ a t' = x) :=
          fun q => ht' (h1 t t' (q.2.2.2.1.trans q.2.2.2.2.symm) q.2.2.1).symm
        rw [if_neg this]
      · intro q; exact absurd (Finset.mem_univ _) q
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_
      have : ¬ (g t = i ∧ g t' = j ∧ b t = b t' ∧ a t = x ∧ a t' = x) := by
        intro q
        have e := h1 t t' (q.2.2.2.1.trans q.2.2.2.2.symm) q.2.2.1
        apply hij; rw [← q.1, ← q.2.1, e]
      rw [if_neg this]
  refine ⟨K, ?_, ?_, ?_⟩
  · intro i j hij; rw [HT, if_neg hij]
  · intro i; rw [HT, if_pos rfl, Complex.ofReal_re]; exact h4 i
  · ext x x'
    rw [Matrix.sum_apply]
    simp only [H]
    rw [Finset.sum_comm]
    have step : ∀ t, ∑ i, ∑ t', (if g t = i ∧ g t' = i ∧ b t = b t' ∧ a t = x ∧ a t' = x' then ((c t : ℂ) * c t') else 0)
        = if a t = x ∧ x = x' then ((c t ^ 2 : ℝ) : ℂ) else 0 := by
      intro t
      rw [Finset.sum_eq_single (g t)]
      · rw [Finset.sum_eq_single t]
        · by_cases q : a t = x ∧ x = x'
          · obtain ⟨q1, q2⟩ := q
            subst q2
            simp [q1, sq]
          · rw [if_neg q, if_neg]
            intro q'; exact q ⟨q'.2.2.2.1, q'.2.2.2.1.symm.trans q'.2.2.2.2⟩
        · intro t' _ ht'
          have : ¬ (g t = g t ∧ g t' = g t ∧ b t = b t' ∧ a t = x ∧ a t' = x') :=
            fun q => ht' (h2 t t' q.2.1.symm q.2.2.1).symm
          rw [if_neg this]
        · intro q; exact absurd (Finset.mem_univ _) q
      · intro i _ hi
        refine Finset.sum_eq_zero fun t' _ => ?_
        have : ¬ (g t = i ∧ g t' = i ∧ b t = b t' ∧ a t = x ∧ a t' = x') := fun q => hi q.1.symm
        rw [if_neg this]
      · intro q; exact absurd (Finset.mem_univ _) q
    simp only [step]
    by_cases hx : x = x'
    · subst hx
      simp only [and_true, Matrix.one_apply_eq]
      have := h3 x
      rw [← Complex.ofReal_one, ← this, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    · simp [hx, Matrix.one_apply_ne hx]

theorem solution (d1 d2 r : ℕ) (hd2 : 0 < d2) (h1 : (d1 : ℝ) / d2 ≤ r) (h2 : r ≤ d1 * d2) :
    ∃ K : Fin r → Matrix (Fin d2) (Fin d1) ℂ,
      (∀ i j, i ≠ j → Matrix.trace ((K i)ᴴ * K j) = 0) ∧
      (∀ i, (Matrix.trace ((K i)ᴴ * K i)).re ≤ 2 * (d1 : ℝ) / r) ∧
      ∑ i, (K i)ᴴ * K i = 1 := by
  rcases Nat.eq_zero_or_pos d1 with hd | hd
  · subst hd
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro i j _; simp
    · intro i; simp
    · exact Subsingleton.elim _ _
  have hle : d1 ≤ r * d2 := by
    have : (d1 : ℝ) ≤ r * d2 := (div_le_iff₀ (by exact_mod_cast hd2)).mp h1
    exact_mod_cast this
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; omega
    · exact h
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdR : (0 : ℝ) < d1 := by exact_mod_cast hd
  rcases le_or_gt d1 r with hc | hc
  · -- case d1 ≤ r
    let a : Fin r → Fin d1 := fun t => ⟨t % d1, Nat.mod_lt _ hd⟩
    let b : Fin r → Fin d2 := fun t => ⟨t / d1, Nat.div_lt_of_lt_mul (lt_of_lt_of_le t.2 h2)⟩
    let n : Fin d1 → ℝ := fun x => ((Finset.univ.filter fun t : Fin r => a t = x).card : ℝ)
    have hq1 : 1 ≤ r / d1 := (Nat.one_le_div_iff hd).mpr hc
    have hn : ∀ x, (r : ℝ) ≤ 2 * d1 * n x := by
      intro x
      have hcard : r / d1 ≤ (Finset.univ.filter fun t : Fin r => a t = x).card := by
        have hlt : ∀ j ∈ Finset.range (r / d1), (x : ℕ) + j * d1 < r := by
          intro j hj
          have hj' := Finset.mem_range.mp hj
          have h3 : (j + 1) * d1 ≤ (r / d1) * d1 := Nat.mul_le_mul_right _ hj'
          have h4 : (r / d1) * d1 ≤ r := Nat.div_mul_le_self r d1
          have := x.2
          nlinarith
        have := Finset.card_le_card_of_injOn (s := Finset.range (r / d1))
          (t := Finset.univ.filter fun t : Fin r => a t = x)
          (fun j => if h : (x : ℕ) + j * d1 < r then (⟨(x : ℕ) + j * d1, h⟩ : Fin r) else ⟨0, hr⟩)
          (by
            intro j hj
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
            rw [dif_pos (hlt j hj)]
            apply Fin.ext
            simp [a, Nat.mod_eq_of_lt x.2])
          (by
            intro j hj j' hj' e
            simp only [] at e
            rw [dif_pos (hlt j hj), dif_pos (hlt j' hj')] at e
            have e' := congrArg Fin.val e
            simp only [] at e'
            have : j * d1 = j' * d1 := by omega
            exact Nat.eq_of_mul_eq_mul_right hd this)
        simpa using this
      have h5 : r < (r / d1 + 1) * d1 := by
        have := Nat.div_add_mod r d1
        have := Nat.mod_lt r hd
        nlinarith
      have h6 : r ≤ 2 * d1 * (Finset.univ.filter fun t : Fin r => a t = x).card := by nlinarith
      show (r : ℝ) ≤ 2 * d1 * ((Finset.univ.filter fun t : Fin r => a t = x).card : ℝ)
      exact_mod_cast h6
    have hnpos : ∀ x, 0 < n x := by
      intro x; have := hn x; nlinarith
    have hcsq : ∀ t : Fin r, (1 / Real.sqrt (n (a t))) ^ 2 = 1 / n (a t) := by
      intro t; rw [one_div, inv_pow, Real.sq_sqrt (hnpos _).le, one_div]
    refine w14_ChanTomoPT_lemma_7_5_gen d1 d2 r a b id (fun t => 1 / Real.sqrt (n (a t))) ?_ ?_ ?_ ?_
    · intro t t' e1 e2
      have e1' := congrArg Fin.val e1
      have e2' := congrArg Fin.val e2
      simp only [a, b] at e1' e2'
      apply Fin.ext
      rw [← Nat.div_add_mod t d1, ← Nat.div_add_mod t' d1, e1', e2']
    · intro t t' e _; exact e
    · intro x
      simp only [hcsq]
      rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl (g := fun _ => 1 / n x)]
      · rw [Finset.sum_const, nsmul_eq_mul]
        show n x * (1 / n x) = 1
        field_simp [(hnpos x).ne']
      · intro t ht
        rw [(Finset.mem_filter.mp ht).2]
    · intro i
      simp only [hcsq, id]
      rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
      rw [div_le_div_iff₀ (hnpos _) hrR]
      have := hn (a i); linarith
  · -- case r < d1
    let g : Fin d1 → Fin r := fun t => ⟨t % r, Nat.mod_lt _ hr⟩
    let b : Fin d1 → Fin d2 := fun t => ⟨t / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_le t.2 hle)⟩
    refine w14_ChanTomoPT_lemma_7_5_gen d1 d2 r id b g (fun _ => 1) ?_ ?_ ?_ ?_
    · intro t t' e _; exact e
    · intro t t' e1 e2
      have e1' := congrArg Fin.val e1
      have e2' := congrArg Fin.val e2
      simp only [g, b] at e1' e2'
      apply Fin.ext
      rw [← Nat.div_add_mod t r, ← Nat.div_add_mod t' r, e1', e2']
    · intro x
      simp
    · intro i
      simp only [one_pow]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun t : Fin d1 => g t = i).card ≤ d1 / r + 1 := by
        have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun t : Fin d1 => g t = i)
          (t := Finset.range (d1 / r + 1)) (fun t => (t : ℕ) / r)
          (by
            intro t _
            simp only [Finset.coe_range, Set.mem_Iio]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right t.2.le))
          (by
            intro t ht t' ht' e
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ht'
            have e1' := congrArg Fin.val (ht.trans ht'.symm)
            simp only [g] at e1'
            simp only [] at e
            apply Fin.ext
            rw [← Nat.div_add_mod t r, ← Nat.div_add_mod t' r, e1', e])
        simpa using this
      have hq1 : 1 ≤ d1 / r := (Nat.one_le_div_iff hr).mpr hc.le
      have h7 : (d1 / r) * r ≤ d1 := Nat.div_mul_le_self d1 r
      have h8 : (Finset.univ.filter fun t : Fin d1 => g t = i).card * r ≤ 2 * d1 := by nlinarith
      rw [le_div_iff₀ hrR]
      exact_mod_cast h8
