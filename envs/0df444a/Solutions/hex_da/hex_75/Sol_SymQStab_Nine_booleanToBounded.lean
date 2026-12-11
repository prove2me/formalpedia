-- Prove2me | solution 1 for SymQStab.Nine.booleanToBounded
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:35.507024+00:00
-- url     : https://prove2.me/submissions/e1f038d8-f1d6-44b4-93f0-607166bffffe

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma F9_nonneg (t : ℝ) : 0 ≤ F9 t := by
  unfold F9
  positivity

private lemma pow_two_mul_convex_ineq (k : ℕ) {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ (2 * k) ≤ a * u ^ (2 * k) + b * v ^ (2 * k) := by
  have hconv := (convexOn_pow (2 * k)).2 (Set.mem_Ici.mpr (abs_nonneg u))
    (Set.mem_Ici.mpr (abs_nonneg v)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have h1 : (a * u + b * v) ^ (2 * k) = |a * u + b * v| ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  have h2 : |a * u + b * v| ^ (2 * k) ≤ (a * |u| + b * |v|) ^ (2 * k) := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * k)
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hu : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have hv : |v| ^ (2 * k) = v ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  rw [h1]
  refine h2.trans (hconv.trans ?_)
  rw [hu, hv]

private lemma F9_convex_ineq {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    F9 (a * u + b * v) ≤ a * F9 u + b * F9 v := by
  have h2 := pow_two_mul_convex_ineq 1 (u := u) (v := v) ha hb hab
  have h4 := pow_two_mul_convex_ineq 2 (u := u) (v := v) ha hb hab
  have h6 := pow_two_mul_convex_ineq 3 (u := u) (v := v) ha hb hab
  have h8 := pow_two_mul_convex_ineq 4 (u := u) (v := v) ha hb hab
  norm_num at h2 h4 h6 h8
  unfold F9
  linarith

private lemma expect_F9_noiseOp_convex {N : ℕ} (ρ : ℝ) (f₁ f₂ : (Fin N → Bool) → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    expect (fun x => F9 (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)) ≤
      a * expect (fun x => F9 (noiseOp ρ f₁ x)) + b * expect (fun x => F9 (noiseOp ρ f₂ x)) := by
  have hop : ∀ x, noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x =
      a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x := by
    intro x
    unfold noiseOp
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
  unfold expect
  have hsum : ∑ x, F9 (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x) ≤
      a * ∑ x, F9 (noiseOp ρ f₁ x) + b * ∑ x, F9 (noiseOp ρ f₂ x) := by
    calc ∑ x, F9 (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)
        = ∑ x, F9 (a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x) :=
            Finset.sum_congr rfl fun x _ => by rw [hop x]
      _ ≤ ∑ x, (a * F9 (noiseOp ρ f₁ x) + b * F9 (noiseOp ρ f₂ x)) :=
            Finset.sum_le_sum fun x _ => F9_convex_ineq ha hb hab
      _ = a * ∑ x, F9 (noiseOp ρ f₁ x) + b * ∑ x, F9 (noiseOp ρ f₂ x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [div_le_iff₀ h2N]
  have hdiv1 : a * ((∑ x, F9 (noiseOp ρ f₁ x)) / 2 ^ N) * 2 ^ N = a * ∑ x, F9 (noiseOp ρ f₁ x) := by
    field_simp
  have hdiv2 : b * ((∑ x, F9 (noiseOp ρ f₂ x)) / 2 ^ N) * 2 ^ N = b * ∑ x, F9 (noiseOp ρ f₂ x) := by
    field_simp
  linarith [add_mul (a * ((∑ x, F9 (noiseOp ρ f₁ x)) / 2 ^ N))
    (b * ((∑ x, F9 (noiseOp ρ f₂ x)) / 2 ^ N)) ((2 : ℝ) ^ N)]

private lemma sum_pm_one_ne_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hodd : Odd s.card) {f : α → ℝ} (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    1 ≤ |∑ x ∈ s, f x| := by
  let s₁ := s.filter (fun x => f x = 1)
  let s₂ := s.filter (fun x => f x = -1)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s₁, s₂, Finset.mem_filter] at hx1 hx2
    linarith
  have hunion : s₁ ∪ s₂ = s := by
    ext x
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hf x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : s₁.card + s₂.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum : ∑ x ∈ s, f x = (s₁.card : ℝ) - (s₂.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ s₁, f x = (s₁.card : ℝ) := by
      calc ∑ x ∈ s₁, f x = ∑ _x ∈ s₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = (s₁.card : ℝ) := by simp
    have hs2 : ∑ x ∈ s₂, f x = -(s₂.card : ℝ) := by
      calc ∑ x ∈ s₂, f x = ∑ _x ∈ s₂, (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = -(s₂.card : ℝ) := by simp
    rw [hs1, hs2]; ring
  have hne : s₁.card ≠ s₂.card := by
    intro heq
    rw [heq, ← two_mul] at hcard
    rcases hodd with ⟨m, hm⟩
    omega
  rw [hsum]
  have hcast : ((s₁.card : ℤ) - (s₂.card : ℤ)) ≠ 0 := by omega
  have habs_int : (1 : ℤ) ≤ |(s₁.card : ℤ) - (s₂.card : ℤ)| := Int.one_le_abs hcast
  exact_mod_cast habs_int

theorem solution :
    Q9AtNineBoolean → Q9AtNineBounded := by
  intro hbool N f ρ hbal hbdd hρ
  by_cases hN0 : N = 0
  · subst hN0
    have hf0 : ∀ x, f x = 0 := by
      intro x
      have hsub : ∀ y : Fin 0 → Bool, y = x := fun y => Subsingleton.elim y x
      have hsum : ∑ y : Fin 0 → Bool, f y = f x := by
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
        intro y _ hyx; exact absurd (hsub y) hyx
      have := hbal
      unfold IsBalanced at this
      linarith
    have hop0 : ∀ x, noiseOp ρ f x = 0 := fun x => by
      unfold noiseOp
      simp [hf0]
    unfold expect
    have hF0 : F9 0 = 0 := by unfold F9; norm_num
    simp [hop0, hF0]
    exact F9_nonneg |ρ|
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let countNonBool : ((Fin N → Bool) → ℝ) → ℕ :=
    fun g => (Finset.univ.filter (fun x => |g x| < 1)).card
  have hind : ∀ k : ℕ, ∀ g : (Fin N → Bool) → ℝ,
      countNonBool g ≤ k → IsBalanced g → IsBounded g →
      expect (fun x => F9 (noiseOp ρ g x)) ≤ F9 |ρ| := by
    intro k
    induction k with
    | zero =>
      intro g hk hg_bal hg_bdd
      have hk0 : countNonBool g = 0 := Nat.eq_zero_of_le_zero hk
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hk0
      have hg_bool : IsBoolean g := by
        intro x
        have h1 : ¬ (|g x| < 1) := hk0 (Finset.mem_univ x)
        have h2 : |g x| = 1 := le_antisymm (hg_bdd x) (not_lt.mp h1)
        exact abs_eq (by norm_num) |>.mp h2
      exact hbool N g ρ hg_bal hg_bool hρ
    | succ k ih =>
      intro g hk hg_bal hg_bdd
      by_cases hle : countNonBool g ≤ k
      · exact ih g hle hg_bal hg_bdd
      have hcard_eq : countNonBool g = k + 1 :=
        Nat.le_antisymm hk (Nat.succ_le_of_lt (Nat.not_le.mp hle))
      have hne_empty : (Finset.univ.filter (fun x => |g x| < 1)).Nonempty := by
        rw [← Finset.card_pos]
        change 0 < countNonBool g
        rw [hcard_eq]
        exact Nat.succ_pos k
      obtain ⟨x₁, hx₁_mem⟩ := hne_empty
      have hx₁ : |g x₁| < 1 := (Finset.mem_filter.mp hx₁_mem).2
      have hex₂ : ∃ x₂, x₂ ≠ x₁ ∧ |g x₂| < 1 := by
        by_contra hno
        push_neg at hno
        let s := Finset.univ.erase x₁
        have hs_odd : Odd s.card := by
          have hsc : s.card = 2 ^ N - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ,
                Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          rw [hsc]
          have hpow_even : Even (2 ^ N) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN_pos
            rw [pow_succ']
            exact ⟨2 ^ m, by ring⟩
          rcases hpow_even with ⟨m, hm⟩
          have hm_pos : 1 ≤ m := by
            have : 2 ≤ 2 ^ N := Nat.le_self_pow hN0 2
            omega
          refine ⟨m - 1, ?_⟩
          omega
        have hs_pm : ∀ x ∈ s, g x = 1 ∨ g x = -1 := by
          intro x hx
          have hne : x ≠ x₁ := (Finset.mem_erase.mp hx).1
          have h1 : |g x| = 1 := le_antisymm (hg_bdd x) (hno x hne)
          exact (abs_eq (by norm_num)).mp h1
        have hsum_ge : 1 ≤ |∑ x ∈ s, g x| := sum_pm_one_ne_zero hs_odd hs_pm
        have hsum_eq : ∑ x ∈ s, g x = -g x₁ := by
          have := Finset.add_sum_erase Finset.univ g (Finset.mem_univ x₁)
          have hbal' : ∑ x, g x = 0 := hg_bal
          linarith
        rw [hsum_eq, abs_neg] at hsum_ge
        linarith
      obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex₂
      let t_p := min (1 - g x₁) (1 + g x₂)
      let t_m := min (1 + g x₁) (1 - g x₂)
      have htp_pos : 0 < t_p := lt_min (by linarith [(abs_lt.mp hx₁).2]) (by linarith [(abs_lt.mp hx₂).1])
      have htm_pos : 0 < t_m := lt_min (by linarith [(abs_lt.mp hx₁).1]) (by linarith [(abs_lt.mp hx₂).2])
      let d : (Fin N → Bool) → ℝ := fun x => if x = x₁ then 1 else if x = x₂ then -1 else 0
      let g_p : (Fin N → Bool) → ℝ := fun x => g x + t_p * d x
      let g_m : (Fin N → Bool) → ℝ := fun x => g x - t_m * d x
      have hd_sum : ∑ x, d x = 0 := by
        have h1 : ∑ x, d x = d x₁ + ∑ x ∈ Finset.univ.erase x₁, d x :=
          (Finset.add_sum_erase Finset.univ d (Finset.mem_univ x₁)).symm
        have h2 : ∑ x ∈ Finset.univ.erase x₁, d x = d x₂ := by
          rw [Finset.sum_eq_single_of_mem x₂ (Finset.mem_erase.mpr ⟨hx₂_ne, Finset.mem_univ x₂⟩)]
          intro x hx hxx₂
          have hxx₁ : x ≠ x₁ := (Finset.mem_erase.mp hx).1
          simp [d, hxx₁, hxx₂]
        have hd1 : d x₁ = 1 := by simp [d]
        have hd2 : d x₂ = -1 := by simp [d, hx₂_ne]
        linarith
      have hgp_bal : IsBalanced g_p := by
        unfold IsBalanced
        simp only [g_p, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero]
        exact hg_bal
      have hgm_bal : IsBalanced g_m := by
        unfold IsBalanced
        simp only [g_m, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum, mul_zero, sub_zero]
        exact hg_bal
      have hgp_bdd : IsBounded g_p := by
        intro x
        by_cases h1 : x = x₁
        · subst h1
          have htp1 : t_p ≤ 1 - g x := min_le_left _ _
          have htp2 : 0 ≤ t_p := htp_pos.le
          have hx1b : |g x| ≤ 1 := hg_bdd x
          rw [abs_le] at hx1b ⊢
          simp only [g_p, d, ↓reduceIte, mul_one]
          exact ⟨by linarith, by linarith⟩
        · by_cases h2 : x = x₂
          · subst h2
            have htp1 : t_p ≤ 1 + g x := min_le_right _ _
            have htp2 : 0 ≤ t_p := htp_pos.le
            have hx2b : |g x| ≤ 1 := hg_bdd x
            rw [abs_le] at hx2b ⊢
            simp only [g_p, d, h1, ↓reduceIte, mul_neg, mul_one]
            exact ⟨by linarith, by linarith⟩
          · simp only [g_p, d, h1, h2, ↓reduceIte, mul_zero, add_zero]
            exact hg_bdd x
      have hgm_bdd : IsBounded g_m := by
        intro x
        by_cases h1 : x = x₁
        · subst h1
          have htm1 : t_m ≤ 1 + g x := min_le_left _ _
          have htm2 : 0 ≤ t_m := htm_pos.le
          have hx1b : |g x| ≤ 1 := hg_bdd x
          rw [abs_le] at hx1b ⊢
          simp only [g_m, d, ↓reduceIte, mul_one]
          exact ⟨by linarith, by linarith⟩
        · by_cases h2 : x = x₂
          · subst h2
            have htm1 : t_m ≤ 1 - g x := min_le_right _ _
            have htm2 : 0 ≤ t_m := htm_pos.le
            have hx2b : |g x| ≤ 1 := hg_bdd x
            rw [abs_le] at hx2b ⊢
            simp only [g_m, d, h1, ↓reduceIte, mul_neg, mul_one]
            exact ⟨by linarith, by linarith⟩
          · simp only [g_m, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]
            exact hg_bdd x
      have hgp_card : countNonBool g_p ≤ k := by
        have hsub : Finset.univ.filter (fun x => |g_p x| < 1) ⊂
            Finset.univ.filter (fun x => |g x| < 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · rcases le_total (1 - g x₁) (1 + g x₂) with hmin | hmin
            · refine ⟨x₁, hx₁_mem, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_p, d, ↓reduceIte, mul_one]
              have : t_p = 1 - g x₁ := min_eq_left hmin
              rw [this]; norm_num
            · refine ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx₂⟩, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_p, d, hx₂_ne, ↓reduceIte, mul_neg, mul_one]
              have : t_p = 1 + g x₂ := min_eq_right hmin
              rw [this]; norm_num
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_cases h1 : x = x₁
            · subst h1; exact hx₁
            · by_cases h2 : x = x₂
              · subst h2; exact hx₂
              · simpa [g_p, d, h1, h2] using hx
        have hlt := Finset.card_lt_card hsub
        change countNonBool g_p < countNonBool g at hlt
        omega
      have hgm_card : countNonBool g_m ≤ k := by
        have hsub : Finset.univ.filter (fun x => |g_m x| < 1) ⊂
            Finset.univ.filter (fun x => |g x| < 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · rcases le_total (1 + g x₁) (1 - g x₂) with hmin | hmin
            · refine ⟨x₁, hx₁_mem, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_m, d, ↓reduceIte, mul_one]
              have : t_m = 1 + g x₁ := min_eq_left hmin
              rw [this]; norm_num
            · refine ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx₂⟩, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, g_m, d, hx₂_ne, ↓reduceIte, mul_neg, mul_one]
              have : t_m = 1 - g x₂ := min_eq_right hmin
              rw [this]; norm_num
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            by_cases h1 : x = x₁
            · subst h1; exact hx₁
            · by_cases h2 : x = x₂
              · subst h2; exact hx₂
              · simpa [g_m, d, h1, h2] using hx
        have hlt := Finset.card_lt_card hsub
        change countNonBool g_m < countNonBool g at hlt
        omega
      have ihp := ih g_p hgp_card hgp_bal hgp_bdd
      have ihm := ih g_m hgm_card hgm_bal hgm_bdd
      let α := t_m / (t_p + t_m)
      let β := t_p / (t_p + t_m)
      have hsum_pos : 0 < t_p + t_m := add_pos htp_pos htm_pos
      have hα : 0 ≤ α := div_nonneg htm_pos.le hsum_pos.le
      have hβ : 0 ≤ β := div_nonneg htp_pos.le hsum_pos.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        have hne : t_p + t_m ≠ 0 := hsum_pos.ne'
        field_simp; ring
      have hg_comb : g = fun x => α * g_p x + β * g_m x := by
        ext x
        dsimp [α, β, g_p, g_m]
        have hne : t_p + t_m ≠ 0 := hsum_pos.ne'
        field_simp; ring
      have hconv := expect_F9_noiseOp_convex ρ g_p g_m hα hβ hαβ
      rw [← hg_comb] at hconv
      calc expect (fun x => F9 (noiseOp ρ g x))
          ≤ α * expect (fun x => F9 (noiseOp ρ g_p x)) + β * expect (fun x => F9 (noiseOp ρ g_m x)) := hconv
        _ ≤ α * F9 |ρ| + β * F9 |ρ| :=
            add_le_add (mul_le_mul_of_nonneg_left ihp hα) (mul_le_mul_of_nonneg_left ihm hβ)
        _ = F9 |ρ| := by rw [← add_mul, hαβ, one_mul]
  exact hind (countNonBool f) f le_rfl hbal hbdd
