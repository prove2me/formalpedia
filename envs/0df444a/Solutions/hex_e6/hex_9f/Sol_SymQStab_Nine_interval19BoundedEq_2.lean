-- Prove2me | solution 2 for SymQStab.Nine.interval19BoundedEq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:20:48.484058+00:00
-- url     : https://prove2.me/submissions/a22a6879-1116-4c2d-a31b-756f04ee6051
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge
import Theorems.hex_38.hex_df.Thm_SymQStab_Nine_sqStrictConvex
import Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict
import Theorems.hex_2c.hex_01.Thm_SymQStab_Nine_intervalLiftStrict
import Theorems.hex_bb.hex_61.Thm_SymQStab_Nine_interval19Bounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma Sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq; ring

private lemma noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = if x i then ρ else -ρ := by
  unfold noiseOp noiseKernel
  have hterm : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then (1 : ℝ) else -1) =
      ∏ j, (if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
            else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)
      (Finset.mem_univ i)]
    symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
                else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
        else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) =
        ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]
    ring
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
    if j = i then (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if b then (1 : ℝ) else -1)
    else (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
  rw [hps]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, Fintype.sum_bool]
    cases x i <;> simp <;> ring
  · intro j _ hji
    simp only [hji, ↓reduceIte, Fintype.sum_bool]
    cases x j <;> simp <;> ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dictator_Sq_value {N : ℕ} {f : (Fin N → Bool) → ℝ} (q ρ : ℝ) (hdict : IsDictator f) :
    expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| := by
  rcases hdict with ⟨i, hi | hi⟩
  · have hf : f = fun y => if y i then (1 : ℝ) else -1 := funext hi
    rw [hf]
    have hop : ∀ x, Sq q (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) = Sq q |ρ| := by
      intro x
      rw [noiseOp_coord ρ i x]
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]
        cases x i <;> simp [Sq_neg]
      · rw [abs_of_neg h]
        cases x i <;> simp [Sq_neg]
    unfold expect
    simp only [hop, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast
    field_simp
  · have hf : f = fun y => -(if y i then (1 : ℝ) else -1) := by
      ext y; rw [hi y]; cases y i <;> norm_num
    rw [hf]
    have hop : ∀ x, noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x =
        -(noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) := by
      intro x; unfold noiseOp; simp [Finset.sum_neg_distrib]
    have hsq : ∀ x, Sq q (noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x) = Sq q |ρ| := by
      intro x
      rw [hop x, Sq_neg, noiseOp_coord ρ i x]
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]; cases x i <;> simp [Sq_neg]
      · rw [abs_of_neg h]; cases x i <;> simp [Sq_neg]
    unfold expect
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast
    field_simp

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

private lemma noiseOp_inv {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ⁻¹ (noiseOp ρ f) x = f x := by
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ z : Fin N → Bool,
      (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (if x = z then f z else 0) := by
    intro z
    have hmul : (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z) * f z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    have hker : ∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z =
        if x = z then 1 else 0 := by
      unfold noiseKernel
      have hprod : ∀ y : Fin N → Bool,
          (∏ i, if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
          (∏ i, if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) =
          ∏ i, (if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
               (if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) := fun y =>
        Finset.prod_mul_distrib.symm
      simp_rw [hprod]
      have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
        (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
        (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
      rw [hps]
      have hcoord : ∀ i : Fin N,
          (∑ b : Bool, (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
                       (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
          (if x i = z i then 1 else 0) := by
        intro i
        rw [Fintype.sum_bool]
        cases hx : x i <;> cases hz : z i <;> simp [hx, hz] <;> field_simp <;> ring
      simp_rw [hcoord]
      by_cases hxz : x = z
      · subst hxz; simp
      · rw [if_neg hxz]
        have hne : ∃ i, x i ≠ z i := by
          by_contra h; push_neg at h; exact hxz (funext h)
        obtain ⟨i, hi⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hker]
    split_ifs <;> simp
  simp_rw [hsum]
  simp

private lemma noiseOp_injective {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    Function.Injective (noiseOp ρ : ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ)) := by
  intro f g hfg
  ext x
  calc f x = noiseOp ρ⁻¹ (noiseOp ρ f) x := (noiseOp_inv hρ f x).symm
    _ = noiseOp ρ⁻¹ (noiseOp ρ g) x := by rw [hfg]
    _ = g x := noiseOp_inv hρ g x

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
    Q9Interval19BoundedEq := by
  intro N f ρ q hbal hbdd hρ_pos hρ_lt hq1 hq9
  have hsconv := SymQStab.Nine.sqStrictConvex q hq1
  have hconv := hsconv.convexOn
  constructor
  · intro heq
    by_contra hndict
    by_cases hbool : IsBoolean f
    · have h9 : ∀ (N' : ℕ) (g : (Fin N' → Bool) → ℝ) (r : ℝ),
          IsBalanced g → IsBoolean g → ¬ IsDictator g → 0 < |r| → |r| < 1 →
            expect (fun x => Sq 9 (noiseOp r g x)) < Sq 9 |r| := by
        intro N' g r hg_bal hg_bool hg_ndict hr_pos hr_lt
        have hker : ∀ x y : Fin N' → Bool, noiseKernel (-r) x y = noiseKernel r (fun i => !x i) y := by
          intro x y; unfold noiseKernel
          refine Finset.prod_congr rfl fun i _ => ?_
          cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring
        have hop : ∀ x : Fin N' → Bool, noiseOp (-r) g x = noiseOp r g (fun i => !x i) := by
          intro x; unfold noiseOp; exact Finset.sum_congr rfl fun y _ => by rw [hker]
        have hneg : expect (fun x => Sq 9 (noiseOp (-r) g x)) = expect (fun x => Sq 9 (noiseOp r g x)) := by
          unfold expect
          have hsum : (∑ x : Fin N' → Bool, Sq 9 (noiseOp (-r) g x)) =
              ∑ x : Fin N' → Bool, Sq 9 (noiseOp r g (fun i => !x i)) :=
            Finset.sum_congr rfl fun x _ => by rw [hop x]
          rw [hsum]
          let e : (Fin N' → Bool) ≃ (Fin N' → Bool) :=
            { toFun := fun x i => !x i, invFun := fun x i => !x i,
              left_inv := fun x => by ext i; simp, right_inv := fun x => by ext i; simp }
          congr 1; exact Fintype.sum_equiv e (fun x => Sq 9 (noiseOp r g (e x))) (fun x => Sq 9 (noiseOp r g x)) (fun _ => rfl)
        have habs : expect (fun x => Sq 9 (noiseOp r g x)) = expect (fun x => Sq 9 (noiseOp |r| g x)) := by
          rcases le_or_gt 0 r with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hneg]
        rw [habs]
        have hf9 := SymQStab.Nine.booleanStrict N' g |r| hg_bal hg_bool hg_ndict hr_pos hr_lt
        have hlhs : 256 * expect (fun x => Sq 9 (noiseOp |r| g x)) - 1 =
            expect (fun x => F9 (noiseOp |r| g x)) := by
          unfold expect
          have hsum : ∑ x, F9 (noiseOp |r| g x) = ∑ x, (256 * Sq 9 (noiseOp |r| g x) - 1) :=
            Finset.sum_congr rfl fun x _ => (SymQStab.Nine.f9Bridge _).symm
          rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have h2N : (2 : ℝ) ^ N' ≠ 0 := by positivity
          push_cast; field_simp
        have hrhs : 256 * Sq 9 |r| - 1 = F9 |r| := SymQStab.Nine.f9Bridge |r|
        linarith
      have hlt := SymQStab.Nine.intervalLiftStrict h9 N f ρ q hbal hbool hndict hρ_pos hρ_lt hq1 hq9
      linarith
    · by_cases hN0 : N = 0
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
          unfold noiseOp; simp [hf0]
        unfold expect at heq
        simp only [hop0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_one, one_mul, div_one] at heq
        have hp : |ρ| ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (by simpa [abs_abs] using hρ_lt.le)
        have hn : -|ρ| ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [Set.mem_Icc] at hp ⊢; exact ⟨by linarith, by linarith⟩
        have hne : |ρ| ≠ -|ρ| := by linarith
        have hlt := hsconv.2 hp hn hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hlt
        have hzero : (1 / 2 : ℝ) * |ρ| + (1 / 2 : ℝ) * (-|ρ|) = 0 := by ring
        rw [hzero, Sq_neg] at hlt
        linarith
      · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
        have hex1 : ∃ x₁, |f x₁| < 1 := by
          by_contra hno
          push_neg at hno
          apply hbool
          intro x
          exact (abs_eq (by norm_num)).mp (le_antisymm (hbdd x) (hno x))
        obtain ⟨x₁, hx₁⟩ := hex1
        have hex₂ : ∃ x₂, x₂ ≠ x₁ ∧ |f x₂| < 1 := by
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
          have hs_pm : ∀ x ∈ s, f x = 1 ∨ f x = -1 := by
            intro x hx
            have hne : x ≠ x₁ := (Finset.mem_erase.mp hx).1
            have h1 : |f x| = 1 := le_antisymm (hbdd x) (hno x hne)
            exact (abs_eq (by norm_num)).mp h1
          have hsum_ge : 1 ≤ |∑ x ∈ s, f x| := sum_pm_one_ne_zero hs_odd hs_pm
          have hsum_eq : ∑ x ∈ s, f x = -f x₁ := by
            have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₁)
            have hbal' : ∑ x, f x = 0 := hbal
            linarith
          rw [hsum_eq, abs_neg] at hsum_ge
          linarith
        obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex₂
        let t_p := min (1 - f x₁) (1 + f x₂)
        let t_m := min (1 + f x₁) (1 - f x₂)
        have htp_pos : 0 < t_p := lt_min (by linarith [(abs_lt.mp hx₁).2]) (by linarith [(abs_lt.mp hx₂).1])
        have htm_pos : 0 < t_m := lt_min (by linarith [(abs_lt.mp hx₁).1]) (by linarith [(abs_lt.mp hx₂).2])
        let d : (Fin N → Bool) → ℝ := fun x => if x = x₁ then 1 else if x = x₂ then -1 else 0
        let g_p : (Fin N → Bool) → ℝ := fun x => f x + t_p * d x
        let g_m : (Fin N → Bool) → ℝ := fun x => f x - t_m * d x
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
          exact hbal
        have hgm_bal : IsBalanced g_m := by
          unfold IsBalanced
          simp only [g_m, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum, mul_zero, sub_zero]
          exact hbal
        have hgp_bdd : IsBounded g_p := by
          intro x
          by_cases h1 : x = x₁
          · subst h1
            have htp1 : t_p ≤ 1 - f x := min_le_left _ _
            have htp2 : 0 ≤ t_p := htp_pos.le
            have hx1b : |f x| ≤ 1 := hbdd x
            rw [abs_le] at hx1b ⊢
            simp only [g_p, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2
              have htp1 : t_p ≤ 1 + f x := min_le_right _ _
              have htp2 : 0 ≤ t_p := htp_pos.le
              have hx2b : |f x| ≤ 1 := hbdd x
              rw [abs_le] at hx2b ⊢
              simp only [g_p, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_p, d, h1, h2, ↓reduceIte, mul_zero, add_zero]
              exact hbdd x
        have hgm_bdd : IsBounded g_m := by
          intro x
          by_cases h1 : x = x₁
          · subst h1
            have htm1 : t_m ≤ 1 + f x := min_le_left _ _
            have htm2 : 0 ≤ t_m := htm_pos.le
            have hx1b : |f x| ≤ 1 := hbdd x
            rw [abs_le] at hx1b ⊢
            simp only [g_m, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2
              have htm1 : t_m ≤ 1 - f x := min_le_right _ _
              have htm2 : 0 ≤ t_m := htm_pos.le
              have hx2b : |f x| ≤ 1 := hbdd x
              rw [abs_le] at hx2b ⊢
              simp only [g_m, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_m, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]
              exact hbdd x
        let α := t_m / (t_p + t_m)
        let β := t_p / (t_p + t_m)
        have hsum_pos : 0 < t_p + t_m := add_pos htp_pos htm_pos
        have hα : 0 < α := div_pos htm_pos hsum_pos
        have hβ : 0 < β := div_pos htp_pos hsum_pos
        have hαβ : α + β = 1 := by
          dsimp [α, β]
          have hne : t_p + t_m ≠ 0 := hsum_pos.ne'
          field_simp; ring
        have hg_comb : f = fun x => α * g_p x + β * g_m x := by
          ext x
          dsimp [α, β, g_p, g_m]
          have hne : t_p + t_m ≠ 0 := hsum_pos.ne'
          field_simp; ring
        have hgp_ne_gm : g_p ≠ g_m := by
          intro h
          have hx1_eq := congr_fun h x₁
          simp only [g_p, g_m, d, ↓reduceIte, mul_one] at hx1_eq
          linarith
        have hρ_ne : ρ ≠ 0 := abs_pos.mp hρ_pos
        have hnop_ne : noiseOp ρ g_p ≠ noiseOp ρ g_m :=
          fun h => hgp_ne_gm (noiseOp_injective hρ_ne h)
        have hx0 : ∃ x₀, noiseOp ρ g_p x₀ ≠ noiseOp ρ g_m x₀ := by
          by_contra h; push_neg at h; exact hnop_ne (funext h)
        obtain ⟨x₀, hx₀⟩ := hx0
        have hop : ∀ x, noiseOp ρ f x = α * noiseOp ρ g_p x + β * noiseOp ρ g_m x := by
          intro x
          conv_lhs => rw [hg_comb]
          unfold noiseOp
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
        have hsum_lt : ∑ x, Sq q (noiseOp ρ f x) <
            ∑ x, (α * Sq q (noiseOp ρ g_p x) + β * Sq q (noiseOp ρ g_m x)) := by
          refine Finset.sum_lt_sum ?_ ⟨x₀, Finset.mem_univ x₀, ?_⟩
          · intro x _
            rw [hop x]
            have hx1 : noiseOp ρ g_p x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_noiseOp_le_one hρ_lt.le hgp_bdd x)
            have hx2 : noiseOp ρ g_m x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_noiseOp_le_one hρ_lt.le hgm_bdd x)
            simpa [smul_eq_mul] using hconv.2 hx1 hx2 hα.le hβ.le hαβ
          · rw [hop x₀]
            have hx1 : noiseOp ρ g_p x₀ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_noiseOp_le_one hρ_lt.le hgp_bdd x₀)
            have hx2 : noiseOp ρ g_m x₀ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_noiseOp_le_one hρ_lt.le hgm_bdd x₀)
            simpa [smul_eq_mul] using hsconv.2 hx1 hx2 hx₀ hα hβ hαβ
        have hexp_lt : expect (fun x => Sq q (noiseOp ρ f x)) <
            α * expect (fun x => Sq q (noiseOp ρ g_p x)) +
            β * expect (fun x => Sq q (noiseOp ρ g_m x)) := by
          unfold expect
          have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          rw [div_lt_iff₀ h2N]
          have hsum_eq : ∑ x, (α * Sq q (noiseOp ρ g_p x) + β * Sq q (noiseOp ρ g_m x)) =
              (α * ((∑ x, Sq q (noiseOp ρ g_p x)) / 2 ^ N) +
               β * ((∑ x, Sq q (noiseOp ρ g_m x)) / 2 ^ N)) * 2 ^ N := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            field_simp
          linarith
        have hgp_le := SymQStab.Nine.interval19Bounded N g_p ρ q hgp_bal hgp_bdd hρ_lt.le hq1.le hq9
        have hgm_le := SymQStab.Nine.interval19Bounded N g_m ρ q hgm_bal hgm_bdd hρ_lt.le hq1.le hq9
        have hcomb_le : α * expect (fun x => Sq q (noiseOp ρ g_p x)) +
            β * expect (fun x => Sq q (noiseOp ρ g_m x)) ≤ Sq q |ρ| := by
          calc α * expect (fun x => Sq q (noiseOp ρ g_p x)) +
               β * expect (fun x => Sq q (noiseOp ρ g_m x))
              ≤ α * Sq q |ρ| + β * Sq q |ρ| :=
                add_le_add (mul_le_mul_of_nonneg_left hgp_le hα.le)
                  (mul_le_mul_of_nonneg_left hgm_le hβ.le)
            _ = Sq q |ρ| := by rw [← add_mul, hαβ, one_mul]
        linarith
  · intro hdict
    exact dictator_Sq_value q ρ hdict
