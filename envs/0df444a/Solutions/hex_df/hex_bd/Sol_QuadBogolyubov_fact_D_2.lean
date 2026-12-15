-- Prove2me | solution 1 for QuadBogolyubov.fact_D_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:40:11.783597+00:00
-- url     : https://prove2.me/submissions/1bc16a46-0f06-4936-b62a-0e143e34509a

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

theorem qb_chi_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> simp [h1, h11]

theorem qb_chi_le (a : ZMod 2) : (-1 : ℝ) ^ a.val ≤ 1 := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases hz a with rfl | rfl <;> simp [h1]

/-- Gauss sum bound for a function with vanishing third derivative. -/
theorem qb_gauss {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (q : E → ZMod 2)
    (hcube : ∀ a b c : E, q (a + b + c) = q (a + b) + q (a + c) + q (b + c) + q a + q b + q c + q 0)
    (ℓ : E → ZMod 2) (hℓ : ∀ x y, ℓ (x + y) = ℓ x + ℓ y) :
    |𝔼 x : E, (-1 : ℝ) ^ (q x + ℓ x).val| ≤ (2 : ℝ) ^ (-((bilinRank (bilin q) : ℝ) / 2)) := by
  classical
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hTadd : ∀ h h' x : E, bilin q (h + h') x = bilin q h x + bilin q h' x := by
    intro h h' x
    simp only [bilin]
    rw [hcube h h' x]
    generalize q (h + h') = t1
    generalize q (h + x) = t2
    generalize q (h' + x) = t3
    generalize q h = t4
    generalize q h' = t5
    generalize q x = t6
    generalize q 0 = t7
    revert t1 t2 t3 t4 t5 t6 t7
    decide
  have hT0 : ∀ x : E, bilin q 0 x = 0 := by
    intro x
    simp only [bilin, zero_add]
    generalize q x = t6
    generalize q 0 = t7
    revert t6 t7
    decide
  have hsymm : ∀ h x : E, bilin q h x = bilin q x h := by
    intro h x; simp only [bilin, add_comm h x]
    generalize q (x + h) = t1
    generalize q h = t4
    generalize q x = t6
    generalize q 0 = t7
    revert t1 t4 t6 t7
    decide
  let T : E →ₗ[ZMod 2] (E → ZMod 2) :=
    { toFun := fun h => bilin q h
      map_add' := fun h h' => funext fun x => hTadd h h' x
      map_smul' := fun c h => by
        rcases hz c with rfl | rfl
        · funext x; simp [hT0]
        · simp }
  have hTapp : ∀ h x, T h x = bilin q h x := fun _ _ => rfl
  have hradd : ∀ h x y : E, bilin q h (x + y) = bilin q h x + bilin q h y := by
    intro h x y
    rw [hsymm h (x + y), hTadd, hsymm x h, hsymm y h]
  set N : ℝ := (Fintype.card E : ℝ) with hN
  set S : ℝ := ∑ x : E, (-1 : ℝ) ^ (q x + ℓ x).val with hS
  have hS2 : S ^ 2 = ∑ h : E, (-1 : ℝ) ^ (q h + q 0 + ℓ h).val *
      ∑ x : E, (-1 : ℝ) ^ (bilin q h x).val := by
    rw [sq, hS, Finset.sum_mul_sum]
    have : ∀ x : E, ∑ y : E, (-1 : ℝ) ^ (q x + ℓ x).val * (-1 : ℝ) ^ (q y + ℓ y).val
        = ∑ h : E, (-1 : ℝ) ^ (q x + ℓ x).val * (-1 : ℝ) ^ (q (x + h) + ℓ (x + h)).val := by
      intro x
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun y => (-1 : ℝ) ^ (q x + ℓ x).val * (-1 : ℝ) ^ (q y + ℓ y).val)).symm
    simp only [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← qb_chi_add, ← qb_chi_add]
    congr 2
    simp only [bilin, hℓ, add_comm x h]
    generalize q (h + x) = t1
    generalize q h = t4
    generalize q x = t6
    generalize q 0 = t7
    generalize ℓ h = t8
    generalize ℓ x = t9
    revert t1 t4 t6 t7 t8 t9
    decide
  have hinner : ∀ h : E, ∑ x : E, (-1 : ℝ) ^ (bilin q h x).val = if T h = 0 then N else 0 := by
    intro h
    by_cases hT : T h = 0
    · rw [if_pos hT]
      have : ∀ x, bilin q h x = 0 := fun x => by rw [← hTapp, hT]; rfl
      simp [this, hN]
    · rw [if_neg hT]
      obtain ⟨y, hy⟩ : ∃ y, T h y ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hT (funext hc)
      have hy1 : bilin q h y = 1 := by
        rcases hz (bilin q h y) with h0 | h1
        · exact absurd h0 hy
        · exact h1
      have e := (Equiv.sum_comp (Equiv.addRight y) (fun x => (-1 : ℝ) ^ (bilin q h x).val))
      simp only [Equiv.coe_addRight, hradd, hy1, qb_chi_add] at e
      have h1v : (-1 : ℝ) ^ (1 : ZMod 2).val = -1 := by
        have : (1 : ZMod 2).val = 1 := rfl
        rw [this, pow_one]
      rw [h1v, ← Finset.sum_mul] at e
      linarith
  have hNnn : 0 ≤ N := Nat.cast_nonneg _
  have hbound : S ^ 2 ≤ N * (Fintype.card (LinearMap.ker T) : ℝ) := by
    rw [hS2]
    calc ∑ h : E, (-1 : ℝ) ^ (q h + q 0 + ℓ h).val * ∑ x : E, (-1 : ℝ) ^ (bilin q h x).val
        ≤ ∑ h : E, if T h = 0 then N else 0 := by
          apply Finset.sum_le_sum
          intro h _
          rw [hinner h]
          apply mul_le_of_le_one_left _ (qb_chi_le _)
          split_ifs
          · exact hNnn
          · exact le_refl _
      _ = N * (Fintype.card (LinearMap.ker T) : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
            mul_comm]
          congr 2
          rw [Fintype.card_subtype]
          congr 1
          ext x; simp
  have hspan : Submodule.span (ZMod 2) (Set.range (bilin q)) = LinearMap.range T := by
    have : Set.range (bilin q) = (LinearMap.range T : Set (E → ZMod 2)) := by
      ext f; simp [T]
    rw [this, Submodule.span_eq]
  have hrank : bilinRank (bilin q) = Module.finrank (ZMod 2) (LinearMap.range T) := by
    unfold bilinRank; rw [hspan]
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  set r := Module.finrank (ZMod 2) (LinearMap.range T) with hr
  set k := Module.finrank (ZMod 2) (LinearMap.ker T) with hk
  have hcardE : N = (2 : ℝ) ^ r * 2 ^ k := by
    rw [hN, Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card, ← hrn, pow_add]
    push_cast; ring
  have hcardK : (Fintype.card (LinearMap.ker T) : ℝ) = (2 : ℝ) ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker T), ZMod.card]
    push_cast; ring
  rw [Fintype.expect_eq_sum_div_card, hrank]
  have hB : ((2 : ℝ) ^ (-((r : ℝ) / 2))) ^ 2 = ((2 : ℝ) ^ r)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((r : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(r : ℝ) := by push_cast; ring
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [hB, div_pow]
  show S ^ 2 / N ^ 2 ≤ _
  rw [hcardK] at hbound
  rw [hcardE] at hbound ⊢
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc S ^ 2 ≤ 2 ^ r * 2 ^ k * 2 ^ k := hbound
    _ = ((2 : ℝ) ^ r)⁻¹ * (2 ^ r * 2 ^ k) ^ 2 := by field_simp

theorem solution {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsQuadraticPoly q)
    (ℓ : Module.Dual (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) (hr : bilinRank (bilin q) = r) :
    |𝔼 x : Fin n → ZMod 2, (-1 : ℝ) ^ (q x + ℓ x).val| ≤ (2 : ℝ) ^ (-((r : ℝ) / 2)) := by
  rw [← hr]
  refine qb_gauss q (fun a b c => ?_) (fun x => ℓ x) (fun x y => map_add ℓ x y)
  have := qb_cube q hq 0 a b c
  simpa only [zero_add] using this
