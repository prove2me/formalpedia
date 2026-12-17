-- Prove2me | solution 1 for QStab.Sec9.Cells.boundedLiftBand
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T01:24:13.985479+00:00
-- url     : https://prove2.me/submissions/61575413-3c26-4e29-aed4-341edaab1219

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit)
open SymQStab.Structure (R_old)
lemma sqrt_concave_ineq {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hdiff : a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
      a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    calc a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
        = a * (Real.sqrt x ^ 2) + b * (Real.sqrt y ^ 2) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 := by
            rw [hsx, hsy]
      _ = (a - a ^ 2) * Real.sqrt x ^ 2 + (b - b ^ 2) * Real.sqrt y ^ 2 -
            2 * a * b * (Real.sqrt x * Real.sqrt y) := by ring
      _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
            rw [ha', hb']; ring
  have hnonneg : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by positivity
  linarith

private lemma D_eq_sqrt_half {t : ℝ} (ht : |t| ≤ 1) :
    D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  have h1 : 0 ≤ (1 + t) / 2 := by linarith [(abs_le.mp ht).1]
  have h2 : 0 ≤ (1 - t) / 2 := by linarith [(abs_le.mp ht).2]
  have h12 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  have hprod : Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2) = Real.sqrt (1 - t ^ 2) / 2 := by
    rw [← Real.sqrt_mul h1]
    have hmul : (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 4 := by ring
    rw [hmul, Real.sqrt_div h12]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : Real) = (2 : Real) ^ 2 by norm_num, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (by norm_num)]
    rw [h4]
  have hsq : (Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2)) ^ 2 =
      1 + Real.sqrt (1 - t ^ 2) := by
    calc (Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2)) ^ 2
        = Real.sqrt ((1 + t) / 2) ^ 2 + Real.sqrt ((1 - t) / 2) ^ 2 +
            2 * (Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2)) := by ring
      _ = (1 + t) / 2 + (1 - t) / 2 + 2 * (Real.sqrt (1 - t ^ 2) / 2) := by
            rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hprod]
      _ = 1 + Real.sqrt (1 - t ^ 2) := by ring
  unfold D
  rw [← hsq, Real.sqrt_sq (by positivity)]

private lemma D_concave_ineq {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    a * D u + b * D v ≤ D (a * u + b * v) := by
  have huv : |a * u + b * v| ≤ 1 := by
    rw [abs_le]
    have hu' := abs_le.mp hu
    have hv' := abs_le.mp hv
    constructor <;> nlinarith
  rw [D_eq_sqrt_half hu, D_eq_sqrt_half hv, D_eq_sqrt_half huv]
  have hp1 : 0 ≤ (1 + u) / 2 := by linarith [(abs_le.mp hu).1]
  have hp2 : 0 ≤ (1 + v) / 2 := by linarith [(abs_le.mp hv).1]
  have hm1 : 0 ≤ (1 - u) / 2 := by linarith [(abs_le.mp hu).2]
  have hm2 : 0 ≤ (1 - v) / 2 := by linarith [(abs_le.mp hv).2]
  have hc1 := sqrt_concave_ineq ha hb hab hp1 hp2
  have hc2 := sqrt_concave_ineq ha hb hab hm1 hm2
  have hlin1 : a * ((1 + u) / 2) + b * ((1 + v) / 2) = (1 + (a * u + b * v)) / 2 := by
    calc a * ((1 + u) / 2) + b * ((1 + v) / 2)
        = (a + b) / 2 + (a * u + b * v) / 2 := by ring
      _ = (1 + (a * u + b * v)) / 2 := by rw [hab]; ring
  have hlin2 : a * ((1 - u) / 2) + b * ((1 - v) / 2) = (1 - (a * u + b * v)) / 2 := by
    calc a * ((1 - u) / 2) + b * ((1 - v) / 2)
        = (a + b) / 2 - (a * u + b * v) / 2 := by ring
      _ = (1 - (a * u + b * v)) / 2 := by rw [hab]; ring
  rw [hlin1] at hc1
  rw [hlin2] at hc2
  linarith

private lemma noiseKernel_nonneg {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : Fin N → Bool) :
    0 ≤ noiseKernel ρ x y := by
  unfold noiseKernel
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : -1 ≤ ρ := (abs_le.mp hρ).1
  have h2 : ρ ≤ 1 := (abs_le.mp hρ).2
  split_ifs <;> linarith

private lemma sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  have h := Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)
  rw [← h]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  cases x i <;> simp <;> ring

private lemma abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} {g : (Fin N → Bool) → ℝ}
    (hρ : |ρ| ≤ 1) (hg : IsBounded g) (x : Fin N → Bool) :
    |noiseOp ρ g x| ≤ 1 := by
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * g y|
      ≤ ∑ y, |noiseKernel ρ x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |g y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (noiseKernel_nonneg hρ x y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hg y) (noiseKernel_nonneg hρ x y)
    _ = 1 := by simp [sum_noiseKernel]

private lemma deficit_concave {N : ℕ} (ρ : ℝ) (hρ : |ρ| ≤ 1)
    (f₁ f₂ : (Fin N → Bool) → ℝ) (hf₁ : IsBounded f₁) (hf₂ : IsBounded f₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * deficit ρ f₁ + b * deficit ρ f₂ ≤ deficit ρ (fun y => a * f₁ y + b * f₂ y) := by
  have hop : ∀ x, noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x =
      a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x := by
    intro x
    unfold noiseOp
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
  have hexp : a * expect (fun x => D (noiseOp ρ f₁ x)) + b * expect (fun x => D (noiseOp ρ f₂ x)) ≤
      expect (fun x => D (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
    unfold expect
    have hsum : a * ∑ x, D (noiseOp ρ f₁ x) + b * ∑ x, D (noiseOp ρ f₂ x) ≤
        ∑ x, D (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x) := by
      calc a * ∑ x, D (noiseOp ρ f₁ x) + b * ∑ x, D (noiseOp ρ f₂ x)
          = ∑ x, (a * D (noiseOp ρ f₁ x) + b * D (noiseOp ρ f₂ x)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ∑ x, D (a * noiseOp ρ f₁ x + b * noiseOp ρ f₂ x) :=
              Finset.sum_le_sum fun x _ =>
                D_concave_ineq ha hb hab (abs_noiseOp_le_one hρ hf₁ x) (abs_noiseOp_le_one hρ hf₂ x)
        _ = ∑ x, D (noiseOp ρ (fun y => a * f₁ y + b * f₂ y) x) :=
              Finset.sum_congr rfl fun x _ => by rw [hop x]
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [le_div_iff₀ h2N]
    have hdiv1 : a * ((∑ x, D (noiseOp ρ f₁ x)) / 2 ^ N) * 2 ^ N = a * ∑ x, D (noiseOp ρ f₁ x) := by
      field_simp
    have hdiv2 : b * ((∑ x, D (noiseOp ρ f₂ x)) / 2 ^ N) * 2 ^ N = b * ∑ x, D (noiseOp ρ f₂ x) := by
      field_simp
    linarith [add_mul (a * ((∑ x, D (noiseOp ρ f₁ x)) / 2 ^ N))
      (b * ((∑ x, D (noiseOp ρ f₂ x)) / 2 ^ N)) ((2 : ℝ) ^ N)]
  unfold deficit
  have hD : a * D |ρ| + b * D |ρ| = D |ρ| := by rw [← add_mul, hab, one_mul]
  linarith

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


open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit)
open SymQStab.Structure (R_old)

/-- **The band-restricted Boolean-to-bounded lift.**

This is the accepted platform card SymQStab.Half.boundedLift (c1269f04, Proved) with the
radius hypothesis |rho| <= 1 replaced by the band 13/25 <= |rho| <= R_old.  The card proof is
rho-pointwise: the induction on the number of non-Boolean coordinates never changes rho and
the Boolean hypothesis is consumed at the same rho as the conclusion, so the same argument
works on any radius; R_old < 1 supplies the |rho| <= 1 that the kernel lemmas need.

Donor: the accepted card source out/round61/symqstab_src/SymQStab_Half_boundedLift.lean (416 lines).
Differences forced by the local pruned Mathlib: Real.sqrt 4 = 2 via Real.sqrt_sq_eq_abs;
push_neg replaced by an explicit negation; the rfl after rw [Finset.sum_boole] dropped;
simp [h] replaced by norm_num [h]; the two abs_of_nonpos / abs_of_nonneg branches un-swapped.

**This file contains no gap.** -/

theorem solution :
(∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      SymQStab.Spec.IsBalanced f → SymQStab.Spec.IsBoolean f → 13 / 25 ≤ |ρ| →
      |ρ| ≤ SymQStab.Structure.R_old → 0 ≤ SymQStab.Spec.deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      SymQStab.Spec.IsBalanced f → SymQStab.Spec.IsBounded f → 13 / 25 ≤ |ρ| →
      |ρ| ≤ SymQStab.Structure.R_old → 0 ≤ SymQStab.Spec.deficit ρ f) := by
  intro hbool N f ρ hbal hbdd hlo hhi
  have hρ : |ρ| ≤ 1 := by
    have hR : R_old ≤ 1 := by
      unfold R_old
      have hinner : 1 - ((11139 / 10000 : Real) ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
      exact (Real.sqrt_le_one).mpr hinner
    exact le_trans hhi hR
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
    unfold deficit expect
    simp only [hop0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, one_mul, div_one]
    have hD0 : D 0 = Real.sqrt 2 := by norm_num [D]
    have hDrho : D |ρ| ≤ Real.sqrt 2 := by
      unfold D
      refine Real.sqrt_le_sqrt ?_
      have hsq : 1 - |ρ| ^ 2 ≤ 1 := by
        have : 0 ≤ |ρ| ^ 2 := sq_nonneg |ρ|
        linarith
      have hsr : Real.sqrt (1 - |ρ| ^ 2) ≤ 1 := by
        calc Real.sqrt (1 - |ρ| ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
          _ = 1 := Real.sqrt_one
      linarith
    linarith
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let countNonBool : ((Fin N → Bool) → ℝ) → ℕ :=
    fun g => (Finset.univ.filter (fun x => |g x| < 1)).card
  have hind : ∀ k : ℕ, ∀ g : (Fin N → Bool) → ℝ,
      countNonBool g ≤ k → IsBalanced g → IsBounded g →
      0 ≤ deficit ρ g := by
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
      exact hbool N g ρ hg_bal hg_bool hlo hhi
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
        have hno2 : ∀ x₂ : Fin N → Bool, x₂ ≠ x₁ → ¬ (|g x₂| < 1) := by
          intro x₂ hne2
          by_contra hlt
          exact hno ⟨x₂, hne2, hlt⟩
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
          have h1 : |g x| = 1 := le_antisymm (hg_bdd x) (not_lt.mp (hno2 x hne))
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
      have hconc := deficit_concave ρ hρ g_p g_m hgp_bdd hgm_bdd hα hβ hαβ
      rw [← hg_comb] at hconc
      have hnonneg : 0 ≤ α * deficit ρ g_p + β * deficit ρ g_m :=
        add_nonneg (mul_nonneg hα ihp) (mul_nonneg hβ ihm)
      linarith
  exact hind (countNonBool f) f le_rfl hbal hbdd