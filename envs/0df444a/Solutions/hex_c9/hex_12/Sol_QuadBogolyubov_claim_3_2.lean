-- Prove2me | solution 1 for QuadBogolyubov.claim_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:37:32.071395+00:00
-- url     : https://prove2.me/submissions/9fdcf547-a307-4a1e-8e74-6e6da62c5e67

import Mathlib
import Definitions.hex_04.hex_60.Def_QuadBogolyubov_HasRankAtLeast

set_option autoImplicit false

open scoped BigOperators Pointwise

open QuadBogolyubov

theorem qb_finsupp_split {n : ℕ} (s : Fin n →₀ ℕ) (hs : s ≠ 0) :
    ∃ (i : Fin n) (s' : Fin n →₀ ℕ), s = s' + Finsupp.single i 1 ∧
      (s.sum fun _ e => e) = (s'.sum fun _ e => e) + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Finsupp.ext h)
  refine ⟨i, s - Finsupp.single i 1, (Finsupp.sub_add_single_one_cancel hi).symm, ?_⟩
  conv_lhs => rw [← Finsupp.sub_add_single_one_cancel hi]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

theorem qb_finsupp_class {n : ℕ} (s : Fin n →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ 2) :
    s = 0 ∨ (∃ i, s = Finsupp.single i 1) ∨ ∃ i j, s = Finsupp.single i 1 + Finsupp.single j 1 := by
  by_cases h0 : s = 0
  · exact Or.inl h0
  obtain ⟨i, s1, e1, d1⟩ := qb_finsupp_split s h0
  by_cases h1 : s1 = 0
  · right; left; exact ⟨i, by rw [e1, h1, zero_add]⟩
  obtain ⟨j, s2, e2, d2⟩ := qb_finsupp_split s1 h1
  have : s2 = 0 := by
    by_contra h2
    obtain ⟨k, s3, e3, d3⟩ := qb_finsupp_split s2 h2
    omega
  right; right
  exact ⟨j, i, by rw [e1, e2, this, zero_add]⟩

theorem qb_cube_arith : ∀ xi xj ai aj bi bj ci cj : ZMod 2,
    (xi + ai + bi + ci) * (xj + aj + bj + cj) =
      (xi + ai + bi) * (xj + aj + bj) + (xi + ai + ci) * (xj + aj + cj) +
      (xi + bi + ci) * (xj + bj + cj) + (xi + ai) * (xj + aj) + (xi + bi) * (xj + bj) +
      (xi + ci) * (xj + cj) + xi * xj := by decide

theorem qb_cube_arith1 : ∀ xi ai bi ci : ZMod 2,
    (xi + ai + bi + ci) =
      (xi + ai + bi) + (xi + ai + ci) + (xi + bi + ci) + (xi + ai) + (xi + bi) + (xi + ci) + xi := by
  decide

/-- third derivative of a quadratic polynomial vanishes -/
theorem qb_cube {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsQuadraticPoly q)
    (x a b c : Fin n → ZMod 2) :
    q (x + a + b + c) = q (x + a + b) + q (x + a + c) + q (x + b + c) + q (x + a) + q (x + b)
      + q (x + c) + q x := by
  obtain ⟨p, hp, hqp⟩ := hq
  simp only [hqp]
  have hev : ∀ y : Fin n → ZMod 2, MvPolynomial.eval y p
      = ∑ s ∈ p.support, MvPolynomial.eval y (MvPolynomial.monomial s (p.coeff s)) := by
    intro y
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  simp only [hev, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg : (s.sum fun _ e => e) ≤ 2 := le_trans (MvPolynomial.le_totalDegree hs) hp
  simp only [MvPolynomial.eval_monomial]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases qb_finsupp_class s hdeg with h | ⟨i, h⟩ | ⟨i, j, h⟩
  · subst h; simp
    generalize MvPolynomial.coeff 0 p = t
    revert t; decide
  · subst h
    have hprod : ∀ y : Fin n → ZMod 2,
        (Finsupp.single i 1).prod (fun n e => y n ^ e) = y i := by
      intro y; rw [Finsupp.prod_single_index (h := fun n e => y n ^ e) (pow_zero _), pow_one]
    simp only [hprod, Pi.add_apply]
    rw [qb_cube_arith1 (x i) (a i) (b i) (c i)]; ring
  · subst h
    have hprod : ∀ y : Fin n → ZMod 2,
        (Finsupp.single i 1 + Finsupp.single j 1).prod (fun n e => y n ^ e) = y i * y j := by
      intro y
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun n e => y n ^ e) (pow_zero _),
        Finsupp.prod_single_index (h := fun n e => y n ^ e) (pow_zero _), pow_one, pow_one]
    simp only [hprod, Pi.add_apply]
    rw [qb_cube_arith (x i) (x j) (a i) (a j) (b i) (b j) (c i) (c j)]; ring

theorem qb_translate {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) (c : Fin n → ZMod 2) :
    ∃ p' : MvPolynomial (Fin n) (ZMod 2), p'.totalDegree ≤ p.totalDegree ∧
      ∀ x, MvPolynomial.eval x p' = MvPolynomial.eval (x + c) p := by
  refine ⟨∑ s ∈ p.support, MvPolynomial.C (p.coeff s) *
      ∏ i ∈ s.support, (MvPolynomial.X i + MvPolynomial.C (c i)) ^ (s i), ?_, ?_⟩
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le ?_)
    intro s hs
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
    show _ ≤ ∑ i ∈ s.support, s i
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have : (MvPolynomial.X i + MvPolynomial.C (c i) : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; simp
    calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ this
      _ = s i := mul_one _
  · intro x
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [MvPolynomial.eval_monomial, map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp

theorem qb_quad_translate {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsQuadraticPoly q)
    (c : Fin n → ZMod 2) : IsQuadraticPoly (fun x => q (x + c)) := by
  obtain ⟨p, hp, h⟩ := hq
  obtain ⟨p', hp', h'⟩ := qb_translate p c
  exact ⟨p', le_trans hp' hp, fun x => by rw [h' x, ← h]⟩

theorem qb_affine_translate {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsAffinePoly q)
    (c : Fin n → ZMod 2) : IsAffinePoly (fun x => q (x + c)) := by
  obtain ⟨p, hp, h⟩ := hq
  obtain ⟨p', hp', h'⟩ := qb_translate p c
  exact ⟨p', le_trans hp' hp, fun x => by rw [h' x, ← h]⟩

theorem qb_add_self {n : ℕ} (x c : Fin n → ZMod 2) : x + c + c = x := by
  funext i
  have : ∀ a b : ZMod 2, a + b + b = a := by decide
  exact this _ _

noncomputable def qbTranslate {n : ℕ} (W : QuadVariety n) (x₀ : Fin n → ZMod 2) : QuadVariety n where
  d1 := W.d1
  d2 := W.d2
  ℓ := W.ℓ
  a := fun i => W.a i + W.ℓ i x₀
  ℓ_indep := W.ℓ_indep
  q := fun j x => W.q j (x + x₀)
  q_quad := fun j => qb_quad_translate _ (W.q_quad j) x₀
  b := W.b
  q_indep := by
    intro lam hlam ⟨p, hp, h⟩
    apply W.q_indep lam hlam
    refine ⟨fun x => p (x + x₀), qb_affine_translate p hp x₀, ?_⟩
    intro x hx
    have := h (x + x₀) (by intro i; rw [map_add, hx i])
    simp only [qb_add_self] at this
    exact this

theorem solution {n : ℕ} (W : QuadVariety n) (x₀ : Fin n → ZMod 2) :
    ∃ W' : QuadVariety n, W'.carrier = x₀ +ᵥ W.carrier ∧ W'.d1 = W.d1 ∧ W'.d2 = W.d2 ∧
      ∀ r : ℝ, HasRankAtLeast W' r ↔ HasRankAtLeast W r := by
  classical
  refine ⟨qbTranslate W x₀, ?_, rfl, rfl, ?_⟩
  · have hm : ∀ (V : QuadVariety n) (x : Fin n → ZMod 2),
        x ∈ V.carrier ↔ (∀ i, V.ℓ i x = V.a i) ∧ ∀ j, V.q j x = V.b j := by
      intro V x; simp [QuadVariety.carrier]
    have hm' : ∀ x : Fin n → ZMod 2, x ∈ (qbTranslate W x₀).carrier ↔
        (∀ i, W.ℓ i x = W.a i + W.ℓ i x₀) ∧ ∀ j, W.q j (x + x₀) = W.b j := fun x => hm _ x
    ext x
    rw [Finset.mem_vadd_finset, hm']
    constructor
    · intro hx
      refine ⟨x + x₀, ?_, ?_⟩
      · rw [hm]
        refine ⟨fun i => ?_, hx.2⟩
        rw [map_add, hx.1 i, add_assoc]
        have : ∀ a b : ZMod 2, a + (b + b) = a := by decide
        exact this _ _
      · rw [vadd_eq_add, add_comm, qb_add_self]
    · rintro ⟨y, hy, rfl⟩
      rw [hm] at hy
      rw [vadd_eq_add]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [map_add, hy.1 i, add_comm]
      · rw [add_comm x₀ y, qb_add_self]; exact hy.2 j
  · intro r
    have key : ∀ lam : Fin W.d2 → ZMod 2,
        rkOn (qbTranslate W x₀) (fun x => ∑ j, lam j * W.q j (x + x₀))
          = rkOn W (fun x => ∑ j, lam j * W.q j x) := by
      intro lam
      show bilinRank (fun u v : W.dir => bilin (fun x => ∑ j, lam j * W.q j (x + x₀))
          (u : Fin n → ZMod 2) (v : Fin n → ZMod 2)) = _
      unfold rkOn
      congr 1
      funext u v
      simp only [bilin, zero_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h := qb_cube (W.q j) (W.q_quad j) 0 (u : Fin n → ZMod 2) (v : Fin n → ZMod 2) x₀
      simp only [zero_add] at h
      rw [h]
      generalize W.q j ((u : Fin n → ZMod 2) + v) = t1
      generalize W.q j ((u : Fin n → ZMod 2) + x₀) = t2
      generalize W.q j ((v : Fin n → ZMod 2) + x₀) = t3
      generalize W.q j (u : Fin n → ZMod 2) = t4
      generalize W.q j (v : Fin n → ZMod 2) = t5
      generalize W.q j x₀ = t6
      generalize W.q j 0 = t7
      generalize lam j = t8
      revert t1 t2 t3 t4 t5 t6 t7 t8
      decide
    constructor
    · intro h lam hlam
      have := h lam hlam
      rw [← key lam]; exact this
    · intro h lam hlam
      have := h lam hlam
      rw [← key lam] at this; exact this
