-- Prove2me | solution 1 for InfoCausalityGW.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:18:06.491754+00:00
-- url     : https://prove2.me/submissions/8e81bce2-c0d3-4695-866e-8c715fcd24a1

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Theorems.hex_62.hex_6d.Thm_InfoCausalityGW_proposition_3

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace T2

section Gam

variable {B : Type} [Fintype B]

/-- `Γ(u) = ∑_b u_b log₂ (Σu / u_b)` (unnormalized entropy). -/
noncomputable def Gam (u : B → ℝ) : ℝ := ∑ b, -(u b * Real.logb 2 (u b / ∑ b', u b'))

lemma gibbs (a w : B → ℝ) (ha : ∀ c, 0 ≤ a c) (hw : ∀ c, 0 ≤ w c)
    (hsupp : ∀ c, 0 < a c → 0 < w c) :
    ∑ c, a c * Real.logb 2 (w c / a c) ≤ ((∑ c, w c) - ∑ c, a c) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro c _
  rcases (ha c).eq_or_lt with h | h
  · rw [← h]; simp; exact div_nonneg (hw c) hl2.le
  · have hwc := hsupp c h
    rw [Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hl2]
    have := Real.log_le_sub_one_of_pos (div_pos hwc h)
    have e : a c * (w c / a c - 1) = w c - a c := by field_simp
    nlinarith

lemma Gam_nonneg_zero (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) (h0 : ∑ b, u b = 0) : Gam u = 0 := by
  have : ∀ b, u b = 0 := fun b => (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp h0 b
    (Finset.mem_univ b)
  unfold Gam
  simp [this]

lemma Gam_smul (u : B → ℝ) (l : ℝ) (hl : 0 ≤ l) : Gam (fun b => l * u b) = l * Gam u := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]; unfold Gam; simp
  · unfold Gam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.mul_sum, mul_div_mul_left _ _ h.ne']
    ring

lemma Gam_add (u v : B → ℝ) (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) :
    Gam u + Gam v ≤ Gam (fun b => u b + v b) := by
  set S := ∑ b, u b with hS
  set T := ∑ b, v b with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun b _ => hu b)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun b _ => hv b)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hST : ∑ b, (u b + v b) = S + T := by rw [Finset.sum_add_distrib]
  -- key: ∑ u log(u/S) ≥ ∑ u log((u+v)/(S+T))
  have key : ∀ (u v : B → ℝ), (∀ b, 0 ≤ u b) → (∀ b, 0 ≤ v b) →
      ∑ b, u b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b)) ≤
        ∑ b, u b * Real.logb 2 (u b / ∑ b, u b) := by
    intro u v hu hv
    set S := ∑ b, u b
    set T := ∑ b, v b
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun b _ => hu b)
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun b _ => hv b)
    rcases hS0.eq_or_lt with hS | hS
    · have : ∀ b, u b = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp hS.symm b (Finset.mem_univ b)
      simp [this]
    · have hg := gibbs u (fun b => S * (u b + v b) / (S + T)) hu
        (fun b => by have := hu b; have := hv b; positivity)
        (fun b hb => by have := hv b; positivity)
      have hsum : ∑ b, S * (u b + v b) / (S + T) = S := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [show (∑ b, u b) + ∑ b, v b = S + T from rfl]
        field_simp
      rw [hsum, sub_self, zero_div] at hg
      have : ∀ b, u b * Real.logb 2 ((u b + v b) / (S + T)) - u b * Real.logb 2 (u b / S) =
          u b * Real.logb 2 (S * (u b + v b) / (S + T) / u b) := by
        intro b
        rcases (hu b).eq_or_lt with h | h
        · rw [← h]; simp
        · have hv' := hv b
          rw [← mul_sub, ← Real.logb_div (by positivity) (by positivity)]
          congr 2
          field_simp
      have h2 : ∑ b, (u b * Real.logb 2 ((u b + v b) / (S + T)) - u b * Real.logb 2 (u b / S)) ≤ 0 := by
        rw [Finset.sum_congr rfl (fun b _ => this b)]
        exact hg
      rw [Finset.sum_sub_distrib] at h2
      linarith
  have k1 := key u v hu hv
  have k2 := key v u hv hu
  have e3 : ∀ b, (v b + u b) / ((∑ b, v b) + ∑ b, u b) = (u b + v b) / ((∑ b, u b) + ∑ b, v b) := by
    intro b
    rw [add_comm (v b), add_comm (∑ b, v b)]
  simp only [e3] at k2
  unfold Gam
  have hST' : ∑ b, (u b + v b) = (∑ b, u b) + ∑ b, v b := Finset.sum_add_distrib
  rw [hST']
  have : ∑ b, -((u b + v b) * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b))) =
      -(∑ b, u b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b))) -
        ∑ b, v b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [this]
  simp only [Finset.sum_neg_distrib]
  linarith

lemma Gam_sum {ι : Type} (s : Finset ι) (u : ι → B → ℝ) (hu : ∀ i b, 0 ≤ u i b) :
    ∑ i ∈ s, Gam (u i) ≤ Gam (fun b => ∑ i ∈ s, u i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold Gam; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h := Gam_add (u i) (fun b => ∑ j ∈ s, u j b) (hu i)
      (fun b => Finset.sum_nonneg (fun j _ => hu j b))
    have e : (fun b => ∑ j ∈ insert i s, u j b) = fun b => u i b + ∑ j ∈ s, u j b := by
      funext b; rw [Finset.sum_insert hi]
    rw [e]
    linarith

lemma Gam_eq_ent (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) :
    Gam u = (∑ b, u b) * FuchsVdGraaf.entropy (fun b => u b / ∑ b', u b') := by
  rcases (Finset.sum_nonneg (fun b _ => hu b) : (0 : ℝ) ≤ ∑ b, u b).eq_or_lt with h | h
  · rw [Gam_nonneg_zero u hu h.symm, ← h, zero_mul]
  · unfold Gam FuchsVdGraaf.entropy
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    field_simp

end Gam

lemma Gam_alt {B : Type} [Fintype B] (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) :
    Gam u = -(∑ b, u b * Real.logb 2 (u b)) + (∑ b, u b) * Real.logb 2 (∑ b, u b) := by
  rcases (Finset.sum_nonneg (fun b _ => hu b) : (0 : ℝ) ≤ ∑ b, u b).eq_or_lt with h | h
  · have h0 : ∀ b, u b = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp h.symm b (Finset.mem_univ b)
    unfold Gam; simp [h0]
  · unfold Gam
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases (hu b).eq_or_lt with hb | hb
    · rw [← hb]; simp
    · rw [Real.logb_div hb.ne' h.ne']
      ring


section Tool

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma law_marg (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    law p Y y = ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : Y ω = y
  · rw [if_pos h, Finset.sum_eq_single (X ω)]
    · simp [h]
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      exact (Prod.mk.inj h').1.symm
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h'
    exact h (Prod.mk.inj h').2

lemma law_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (a : α) : 0 ≤ law p X a := by
  unfold law
  exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [hp])

lemma condEnt_gam (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    condEnt p X Y = ∑ y, Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y)) := by
  unfold condEnt ent FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type_right]
  have hm : ∀ y, law p Y y = ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) := law_marg p X Y
  simp only [hm]
  rw [show (-∑ y, ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) * Real.logb 2 (law p (fun ω => (X ω, Y ω)) (x, y))) -
      -∑ y, (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) * Real.logb 2 (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) =
      ∑ y, (-(∑ x, law p (fun ω => (X ω, Y ω)) (x, y) * Real.logb 2 (law p (fun ω => (X ω, Y ω)) (x, y))) +
        (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) * Real.logb 2 (∑ x, law p (fun ω => (X ω, Y ω)) (x, y))) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Gam_alt _ (fun x => law_nonneg p hp _ _)]

lemma Gam_nonneg {B : Type} [Fintype B] (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) : 0 ≤ Gam u := by
  unfold Gam
  apply Finset.sum_nonneg
  intro b _
  have hS : u b ≤ ∑ b', u b' := Finset.single_le_sum (fun b' _ => hu b') (Finset.mem_univ b)
  rcases (hu b).eq_or_lt with h | h
  · rw [← h]; simp
  · have : Real.logb 2 (u b / ∑ b', u b') ≤ 0 := by
      apply Real.logb_nonpos (by norm_num) (div_nonneg (hu b) (le_trans (hu b) hS))
      rw [div_le_one (lt_of_lt_of_le h hS)]
      exact hS
    nlinarith

lemma condEnt_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEnt p X Y := by
  rw [condEnt_gam p hp]
  exact Finset.sum_nonneg (fun y _ => Gam_nonneg _ (fun x => law_nonneg p hp _ _))

lemma law_comp {δ : Type} [Fintype δ] [DecidableEq δ] (p : Ω → ℝ) (W : Ω → δ) (F : δ → α) (a : α) :
    law p (fun ω => F (W ω)) a = ∑ w, if F w = a then law p W w else 0 := by
  unfold law
  rw [show (∑ w, if F w = a then ∑ ω, (if W ω = w then p ω else 0) else 0) =
      ∑ w, ∑ ω, (if F w = a ∧ W ω = w then p ω else 0) by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h : F w = a
    · rw [if_pos h]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      simp [h]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro ω _
      simp [h]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single (W ω)]
  · by_cases h : F (W ω) = a
    · simp [h]
    · simp [h]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb h.2.symm
  · simp

lemma condEnt_coarsen (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    condEnt p X Y ≤ condEnt p X (fun ω => g (Y ω)) := by
  classical
  rw [condEnt_gam p hp, condEnt_gam p hp]
  have hlaw : ∀ x z, law p (fun ω => (X ω, g (Y ω))) (x, z) =
      ∑ y ∈ Finset.univ.filter (fun y => g y = z), law p (fun ω => (X ω, Y ω)) (x, y) := by
    intro x z
    have := law_comp p (fun ω => (X ω, Y ω)) (fun w => (w.1, g w.2)) (x, z)
    simp only at this
    rw [this, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : g y = z
      · simp [h]
      · simp [h]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      exact hb (Prod.mk.inj h).1
    · simp
  simp only [hlaw]
  calc ∑ y, Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y))
      = ∑ z, ∑ y ∈ Finset.univ.filter (fun y => g y = z), Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y)) := by
        rw [Finset.sum_fiberwise]
    _ ≤ ∑ z, Gam (fun x => ∑ y ∈ Finset.univ.filter (fun y => g y = z), law p (fun ω => (X ω, Y ω)) (x, y)) := by
        apply Finset.sum_le_sum
        intro z _
        exact Gam_sum _ (fun y x => law p (fun ω => (X ω, Y ω)) (x, y)) (fun y x => law_nonneg p hp _ _)

lemma ent_eq_sum (p : Ω → ℝ) (X : Ω → α) :
    ent p X = -∑ ω, p ω * Real.logb 2 (law p X (X ω)) := by
  unfold ent FuchsVdGraaf.entropy
  congr 1
  conv_lhs => arg 2; ext a; rw [show law p X a = ∑ ω, if X ω = a then p ω else 0 from rfl]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single (X ω)]
  · rw [if_pos rfl]
    rfl
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

lemma ent_equiv {α' : Type} [Fintype α'] [DecidableEq α'] (p : Ω → ℝ) (X : Ω → α) (X' : Ω → α')
    (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') : ent p X = ent p X' := by
  rw [ent_eq_sum, ent_eq_sum]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  congr 2
  unfold law
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  by_cases h1 : X ω' = X ω
  · rw [if_pos h1, if_pos ((h ω' ω).mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h ω' ω).mpr h2))]

lemma condEnt_congr {Ω' : Type} [Fintype Ω'] (p : Ω → ℝ) (q : Ω' → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hq : ∀ ω, 0 ≤ q ω) (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : law p (fun ω => (X ω, Y ω)) = law q (fun ω => (X' ω, Y' ω))) :
    condEnt p X Y = condEnt q X' Y' := by
  rw [condEnt_gam p hp, condEnt_gam q hq, h]

end Tool

section Chain

variable {Ω γ : Type} [Fintype Ω] [Fintype γ] [DecidableEq γ]

def pre {m k : ℕ} (j : ℕ) (r : Fin m → Fin k) : Fin m → Option (Fin k) :=
  fun l => if l.val < j then some (r l) else none

lemma prefixOf_eq {m k : ℕ} (r : Fin m → Fin k) (s : Fin m) : prefixOf r s = pre s.val r := by
  funext l
  simp only [prefixOf, pre, Fin.lt_iff_val_lt_val]

lemma pre_step {m k : ℕ} (r r' : Fin m → Fin k) (i : Fin m) :
    (r i = r' i ∧ pre i.val r = pre i.val r') ↔ pre (i.val + 1) r = pre (i.val + 1) r' := by
  constructor
  · rintro ⟨h1, h2⟩
    funext l
    simp only [pre]
    by_cases hl : l.val < i.val
    · have := congrFun h2 l
      simp only [pre, if_pos hl] at this
      rw [if_pos (by omega), if_pos (by omega)]
      exact this
    · by_cases hli : l.val = i.val
      · have : l = i := Fin.ext hli
        subst this
        rw [if_pos (by omega), if_pos (by omega), h1]
      · rw [if_neg (by omega), if_neg (by omega)]
  · intro h
    constructor
    · have := congrFun h i
      simp only [pre, if_pos (Nat.lt_succ_self _)] at this
      exact Option.some_injective _ this
    · funext l
      have := congrFun h l
      simp only [pre] at this ⊢
      by_cases hl : l.val < i.val
      · rw [if_pos hl, if_pos hl]
        rw [if_pos (by omega), if_pos (by omega)] at this
        exact this
      · rw [if_neg hl, if_neg hl]

theorem chain (p : Ω → ℝ) {m k : ℕ} (R : Ω → (Fin m → Fin k)) (Z : Ω → γ) :
    condEnt p R Z = ∑ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => (prefixOf (R ω) i, Z ω)) := by
  set E : ℕ → ℝ := fun j => ent p (fun ω => (pre j (R ω), Z ω)) with hE
  have hA : ∀ i : Fin m, ent p (fun ω => (R ω i, (prefixOf (R ω) i, Z ω))) = E (i.val + 1) := by
    intro i
    apply ent_equiv
    intro ω ω'
    simp only [prefixOf_eq, Prod.mk.injEq]
    rw [← pre_step]
    tauto
  have hB : ∀ i : Fin m, ent p (fun ω => (prefixOf (R ω) i, Z ω)) = E i.val := by
    intro i
    simp only [prefixOf_eq, hE]
  have hterm : ∀ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => (prefixOf (R ω) i, Z ω)) =
      E (i.val + 1) - E i.val := by
    intro i
    unfold condEnt
    rw [hA i, hB i]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Fin.sum_univ_eq_sum_range (fun j => E (j + 1) - E j) m, Finset.sum_range_sub]
  have hEm : E m = ent p (fun ω => (R ω, Z ω)) := by
    apply ent_equiv
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun l => ?_, h2⟩
      have := congrFun h1 l
      simp only [pre, if_pos l.isLt] at this
      exact Option.some_injective _ this
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  have hE0 : E 0 = ent p Z := by
    apply ent_equiv
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2
      refine ⟨funext fun l => ?_, h2⟩
      simp [pre]
  rw [hEm, hE0]
  rfl

end Chain

section Gap

variable {M B : Type} [Fintype M] [Fintype B]

/-- The Jensen gap `Γ(Σ_m v_m) − Σ_m Γ(v_m)`. -/
noncomputable def gap (v : M → B → ℝ) : ℝ := Gam (fun b => ∑ m, v m b) - ∑ m, Gam (v m)

lemma gap_nonneg (v : M → B → ℝ) (hv : ∀ m b, 0 ≤ v m b) : 0 ≤ gap v := by
  unfold gap
  have := Gam_sum Finset.univ v hv
  linarith

lemma gap_kl (v : M → B → ℝ) (hv : ∀ m b, 0 ≤ v m b) :
    gap v = ∑ m, (∑ b, v m b) * klDiv (fun b => v m b / ∑ b', v m b')
      (fun b => (∑ m', v m' b) / ∑ b', ∑ m', v m' b') := by
  unfold gap Gam klDiv
  set V : B → ℝ := fun b => ∑ m, v m b with hV
  set T : ℝ := ∑ b', ∑ m', v m' b' with hT
  have hV0 : ∀ b, 0 ≤ V b := fun b => Finset.sum_nonneg (fun m _ => hv m b)
  -- rewrite the Γ(V) part as a double sum
  have hVT : ∑ b', V b' = T := by rw [hT, hV]
  have h1 : ∑ b, -(V b * Real.logb 2 (V b / ∑ b', V b')) =
      ∑ m, ∑ b, -(v m b * Real.logb 2 (V b / T)) := by
    rw [hVT, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have : V b * Real.logb 2 (V b / T) = ∑ m, v m b * Real.logb 2 (V b / T) := by
      rw [hV, Finset.sum_mul]
    rw [this, Finset.sum_neg_distrib]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  beta_reduce
  rw [show (∑ m', v m' b) = V b from rfl]
  set S := ∑ b', v m b' with hS
  rcases (hv m b).eq_or_lt with h | h
  · rw [← h]; simp only [zero_mul, neg_zero, sub_zero, zero_div, mul_zero]
  · have hS0 : 0 < S := lt_of_lt_of_le h (Finset.single_le_sum (fun b' _ => hv m b') (Finset.mem_univ b))
    have hVb : 0 < V b := lt_of_lt_of_le h (Finset.single_le_sum (fun m' _ => hv m' b) (Finset.mem_univ m))
    have hT0 : 0 < T := by
      rw [← hVT]
      exact lt_of_lt_of_le hVb (Finset.single_le_sum (f := V) (fun b' _ => hV0 b') (Finset.mem_univ b))
    have e : ∀ X : ℝ, S * (v m b / S * X) = v m b * X := by
      intro X; field_simp
    have key : Real.logb 2 (v m b / S / (V b / T)) =
        Real.logb 2 (v m b / S) - Real.logb 2 (V b / T) :=
      Real.logb_div (by positivity) (by positivity)
    rw [e, key]
    ring

end Gap

section Ent2

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- `cmi` as a difference of conditional entropies, in Γ form. -/
lemma cmi_gap (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi p X Y Z = ∑ z, gap (fun y x => law p (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z))) := by
  have h1 : cmi p X Y Z = condEnt p X Z - condEnt p X (fun ω => (Y ω, Z ω)) := by
    unfold cmi condEnt
    ring
  rw [h1, condEnt_gam p hp, condEnt_gam p hp, Fintype.sum_prod_type_right]
  unfold gap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 2
  funext x
  have := law_comp p (fun ω => (X ω, (Y ω, Z ω))) (fun w => (w.1, w.2.2)) (x, z)
  simp only at this
  rw [this, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      simp
    · intro z' _ hz
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      exact hz (Prod.mk.inj h).2
    · simp
  · intro x' _ hx
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    exact hx (Prod.mk.inj h).1
  · simp

lemma ent_unit (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) : ent p (fun _ => ()) = 0 := by
  unfold ent FuchsVdGraaf.entropy law
  simp [hp1]

lemma subadd (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → α) (Y : Ω → β) :
    ent p (fun ω => (X ω, Y ω)) ≤ ent p X + ent p Y := by
  have h := condEnt_coarsen p hp X Y (fun _ => ())
  unfold condEnt at h
  have e1 : ent p (fun ω => (X ω, ())) = ent p X := by
    apply ent_equiv
    intro ω ω'
    simp
  rw [e1, ent_unit p hp1] at h
  linarith

lemma ent_prod (f : α → ℝ) (g : β → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (hf1 : ∑ a, f a = 1) (hg1 : ∑ b, g b = 1) :
    FuchsVdGraaf.entropy (fun t : α × β => f t.1 * g t.2) =
      FuchsVdGraaf.entropy f + FuchsVdGraaf.entropy g := by
  unfold FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type]
  have : ∀ a b, f a * g b * Real.logb 2 (f a * g b) =
      g b * (f a * Real.logb 2 (f a)) + f a * (g b * Real.logb 2 (g b)) := by
    intro a b
    rcases (hf a).eq_or_lt with ha | ha
    · rw [← ha]; simp
    · rcases (hg b).eq_or_lt with hb | hb
      · rw [← hb]; simp
      · rw [Real.logb_mul ha.ne' hb.ne']
        ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hg1, hf1]
  simp only [one_mul, mul_one]
  ring

end Ent2

section Contr

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

lemma sumB_eq_margA [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA)
    (y : IB) : ∑ b, P a b x y = margA P a x := by
  unfold margA
  have : ∀ y', ∑ b, P a b x y' = ∑ b, P a b x y := fun y' => hP.2.2.2 a x y' y
  rw [Finset.sum_congr rfl (fun y' _ => this y'), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IB : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := IB)
    exact_mod_cast this.ne'
  field_simp

lemma margA_rows [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) :
    ∑ a, margA P a x = 1 := by
  set y := Classical.arbitrary IB
  rw [← hP.2.1 x y]
  exact Finset.sum_congr rfl (fun a _ => (sumB_eq_margA P hP a x y).symm)

lemma contr_gap [Nonempty IB] {M : Type} [Fintype M] (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P)
    (hmarg : ∀ a x, 0 < margA P a x) (η : IA → IB → ℝ)
    (hη : ∀ (x : IA) (y : IB) (w : OA → ℝ), IsProbVec w →
      klDiv (applyChan (chanW P x y) w) (applyChan (chanW P x y) (fun a => margA P a x)) ≤
        η x y * klDiv w (fun a => margA P a x))
    (x : IA) (y : IB) (c : ℝ) (hc : 0 ≤ c) (ch : M → OA → ℝ) (hch0 : ∀ m a, 0 ≤ ch m a)
    (hch1 : ∀ a, ∑ m, ch m a = 1) :
    gap (fun m b => ∑ a, c * ch m a * P a b x y) ≤
      η x y * gap (fun m a => c * margA P a x * ch m a) := by
  set W := chanW P x y with hW
  have hWc : ∀ b a, W b a * margA P a x = P a b x y := by
    intro b a
    rw [hW]
    unfold chanW
    field_simp [(hmarg a x).ne']
  have hWsum : ∀ a, ∑ b, W b a = 1 := by
    intro a
    rw [hW]
    unfold chanW
    rw [← Finset.sum_div, sumB_eq_margA P hNS a x y, div_self (hmarg a x).ne']
  have hP0 : ∀ a b, 0 ≤ P a b x y := fun a b => hNS.1 a b x y
  rcases hc.eq_or_lt with h0 | hcpos
  · -- c = 0
    rw [← h0]
    have e1 : (fun m b => ∑ a, (0 : ℝ) * ch m a * P a b x y) = fun _ _ => 0 := by
      funext m b; simp
    have e2 : (fun m a => (0 : ℝ) * margA P a x * ch m a) = fun _ _ => 0 := by
      funext m a; simp
    rw [e1, e2]
    unfold gap Gam
    simp
  set w : M → OA → ℝ := fun m a => c * margA P a x * ch m a with hw
  have hw0 : ∀ m a, 0 ≤ w m a := fun m a => mul_nonneg (mul_nonneg hc (hmarg a x).le) (hch0 m a)
  have hv : (fun m b => ∑ a, c * ch m a * P a b x y) = fun m b => ∑ a, W b a * w m a := by
    funext m b
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hw]
    simp only
    rw [← hWc b a]
    ring
  rw [hv]
  have hv0 : ∀ m b, 0 ≤ ∑ a, W b a * w m a := by
    intro m b
    refine Finset.sum_nonneg (fun a _ => mul_nonneg ?_ (hw0 m a))
    rw [hW]; unfold chanW
    exact div_nonneg (hP0 a b) (hmarg a x).le
  rw [gap_kl _ hv0, gap_kl _ hw0, Finset.mul_sum]
  have hnorm' : ∀ m, ∑ b, ∑ a, W b a * w m a = ∑ a, w m a := by
    intro m
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_mul, hWsum a, one_mul]
  apply Finset.sum_le_sum
  intro m _
  have hnorm := hnorm' m
  have hVtot : ∑ b', ∑ m', ∑ a, W b' a * w m' a = c := by
    rw [Finset.sum_comm]
    simp only [hnorm']
    rw [Finset.sum_comm]
    have : ∀ a, ∑ m', w m' a = c * margA P a x := by
      intro a
      rw [hw]
      simp only
      rw [← Finset.mul_sum, hch1 a, mul_one]
    simp only [this]
    rw [← Finset.mul_sum, margA_rows P hNS x, mul_one]
  have hWtot : ∑ b', ∑ m', w m' b' = c := by
    have : ∀ a, ∑ m', w m' a = c * margA P a x := by
      intro a
      rw [hw]
      simp only
      rw [← Finset.mul_sum, hch1 a, mul_one]
    simp only [this]
    rw [← Finset.mul_sum, margA_rows P hNS x, mul_one]
  have hVhat : (fun b => (∑ m', ∑ a, W b a * w m' a) / ∑ b', ∑ m', ∑ a, W b' a * w m' a) =
      applyChan W (fun a => margA P a x) := by
    funext b
    rw [hVtot]
    unfold applyChan
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.mul_sum]
    rw [hw]
    simp only
    rw [← Finset.mul_sum, hch1 a, mul_one]
    field_simp
  have hWhat : (fun a => (∑ m', w m' a) / ∑ b', ∑ m', w m' b') = fun a => margA P a x := by
    funext a
    rw [hWtot, hw]
    simp only
    rw [← Finset.mul_sum, hch1 a, mul_one]
    field_simp
  rw [hVhat, hWhat, hnorm]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, w m a := ⟨_, rfl⟩
  rw [← hS]
  rcases (show (0 : ℝ) ≤ S by rw [hS]; exact Finset.sum_nonneg (fun a _ => hw0 m a)).eq_or_lt with hS0 | hS0
  · rw [← hS0]; simp
  · have hvhat : (fun b => (∑ a, W b a * w m a) / S) = applyChan W (fun a => w m a / S) := by
      funext b
      unfold applyChan
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    rw [hvhat]
    have hprob : IsProbVec (fun a => w m a / S) := by
      refine ⟨fun a => div_nonneg (hw0 m a) hS0.le, ?_⟩
      rw [← Finset.sum_div, ← hS, div_self hS0.ne']
    have := hη x y (fun a => w m a / S) hprob
    rw [hW]
    calc S * klDiv (applyChan (chanW P x y) fun a => w m a / S) (applyChan (chanW P x y) fun a => margA P a x)
        ≤ S * (η x y * klDiv (fun a => w m a / S) fun a => margA P a x) :=
          mul_le_mul_of_nonneg_left this hS0.le
      _ = η x y * (S * klDiv (fun a => w m a / S) fun a => margA P a x) := by ring

end Contr

section Slice

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma cmi_eq (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi p X Y Z = condEnt p X Z - condEnt p X (fun ω => (Y ω, Z ω)) := by
  unfold cmi condEnt
  ring

lemma condEnt_equivZ {γ' : Type} [Fintype γ'] [DecidableEq γ'] (p : Ω → ℝ) (X : Ω → α)
    (Z : Ω → γ) (Z' : Ω → γ') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    condEnt p X Z = condEnt p X Z' := by
  unfold condEnt
  rw [ent_equiv p Z Z' h, ent_equiv p (fun ω => (X ω, Z ω)) (fun ω => (X ω, Z' ω)) (by
    intro ω ω'
    simp only [Prod.mk.injEq]
    rw [h ω ω'])]

/-- Restriction of a measure to the slice `M = m`. -/
def slc {μ : Type} [DecidableEq μ] (p : Ω → ℝ) (M : Ω → μ) (m : μ) : Ω → ℝ :=
  fun ω => if M ω = m then p ω else 0

lemma slc_nonneg {μ : Type} [DecidableEq μ] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (M : Ω → μ) (m : μ) :
    ∀ ω, 0 ≤ slc p M m ω := by
  intro ω; unfold slc; split_ifs <;> simp [hp]

lemma slice_sum {μ : Type} [Fintype μ] [DecidableEq μ] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → α) (Y : Ω → β) (M : Ω → μ) :
    condEnt p X (fun ω => (Y ω, M ω)) = ∑ m, condEnt (slc p M m) X Y := by
  rw [condEnt_gam p hp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [condEnt_gam _ (slc_nonneg p hp M m)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  funext x
  unfold law slc
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h1 : X ω = x <;> by_cases h2 : Y ω = y <;> by_cases h3 : M ω = m <;> simp [h1, h2, h3]

end Slice

section PartB2

variable {Ω Ω' ρ α β : Type} [Fintype Ω] [Fintype Ω'] [Fintype ρ] [Fintype α] [Fintype β]
  [DecidableEq ρ] [DecidableEq α] [DecidableEq β]

lemma condEnt_R (μ : Ω → ℝ) (ν : Ω' → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (R : Ω → ρ) (R' : Ω' → ρ) (hlaw : law μ R = law ν R') (F1 : ρ → α) (F2 : ρ → β) :
    condEnt μ (fun ω => F1 (R ω)) (fun ω => F2 (R ω)) =
      condEnt ν (fun ω => F1 (R' ω)) (fun ω => F2 (R' ω)) := by
  apply condEnt_congr μ ν hμ hν
  funext z
  have h1 := law_comp μ R (fun w => (F1 w, F2 w)) z
  have h2 := law_comp ν R' (fun w => (F1 w, F2 w)) z
  rw [h1, h2, hlaw]

lemma condEnt_unit (p : Ω → ℝ) (X : Ω → α) :
    condEnt p X (fun _ => ()) = ent p X - ent p (fun _ => ()) := by
  unfold condEnt
  congr 1
  apply ent_equiv
  intro ω ω'
  simp

lemma chain_unit (p : Ω → ℝ) {m k : ℕ} (R : Ω → (Fin m → Fin k)) :
    condEnt p R (fun _ => ()) = ∑ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => prefixOf (R ω) i) := by
  rw [chain p R (fun _ => ())]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  apply condEnt_equivZ
  intro ω ω'
  simp

end PartB2


section GDefs

structure GProt (n k : ℕ) (ρ M IA IB OA OB : Type) where
  fX : ρ → IA
  fY : Fin n → M → IB
  fG : Fin n → M → OB → Fin k
  chan : ρ → OA → M → ℝ
  Rv : ρ → (Fin n → Fin k)

def GProt.IsValid {n k : ℕ} {ρ M IA IB OA OB : Type} [Fintype M] (π : GProt n k ρ M IA IB OA OB) : Prop :=
  (∀ r a m', 0 ≤ π.chan r a m') ∧ ∀ r a, ∑ m', π.chan r a m' = 1

def gLaw {n k : ℕ} {ρ M IA IB OA OB : Type} (P : Behavior IA IB OA OB) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (s : Fin n) : ρ × OA × OB × M → ℝ :=
  fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2.2 * P ω.2.1 ω.2.2.1 (π.fX ω.1) (π.fY s ω.2.2.2)

def gLawAt {n k : ℕ} {ρ M IA IB OA OB : Type} (P : Behavior IA IB OA OB) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (y : IB) : ρ × OA × OB × M → ℝ :=
  fun ω => pR ω.1 * π.chan ω.1 ω.2.1 ω.2.2.2 * P ω.2.1 ω.2.2.1 (π.fX ω.1) y

noncomputable def gAlice {n k : ℕ} {ρ M IA IB OA OB : Type} [Fintype IB] [Fintype OB] (P : Behavior IA IB OA OB) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) : ρ × OA × M → ℝ :=
  fun ω => pR ω.1 * margA P ω.2.1 (π.fX ω.1) * π.chan ω.1 ω.2.1 ω.2.2

end GDefs

section GPartA

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k : ℕ} {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]

lemma lawL1 (P : Behavior IA IB OA OB) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (y : IB) (b : OB) (m' : M) (r : ρ) :
    law (gLawAt P pR π y) (fun ω => (ω.2.2.1, (ω.2.2.2, ω.1))) (b, (m', r)) =
      ∑ a, pR r * π.chan r a m' * P a b (π.fX r) y := by
  classical
  unfold law gLawAt
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single m']
      · simp
      · intro m'' _ hm
        rw [if_neg]
        intro h
        exact hm (Prod.mk.inj (Prod.mk.inj h).2).1
      · simp
    · intro b' _ hb
      apply Finset.sum_eq_zero
      intro m'' _
      rw [if_neg]
      intro h
      exact hb (Prod.mk.inj h).1
    · simp
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h
    exact hr (Prod.mk.inj (Prod.mk.inj h).2).2
  · simp

lemma lawL2 (P : Behavior IA IB OA OB) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (a : OA) (m' : M) (r : ρ) :
    law (gAlice P pR π) (fun ω => (ω.2.1, (ω.2.2, ω.1))) (a, (m', r)) =
      pR r * margA P a (π.fX r) * π.chan r a m' := by
  classical
  unfold law gAlice
  rw [Finset.sum_eq_single (r, a, m')]
  · simp
  · intro t _ ht
    rw [if_neg]
    intro h
    apply ht
    obtain ⟨r', a', m''⟩ := t
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2.1, h.2.2]
  · simp

lemma lawRB (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (hπ : π.IsValid) (y : IB) (r : ρ) (b : OB) :
    law (gLawAt P pR π y) (fun ω => (ω.1, ω.2.2.1)) (r, b) =
      pR r * ∑ a, P a b (Classical.arbitrary IA) y := by
  classical
  unfold law gLawAt
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type]
    rw [hNS.2.2.1 b (π.fX r) (Classical.arbitrary IA) y |>.symm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [if_true]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hπ.2 r a]
      ring
    · intro b' _ hb
      apply Finset.sum_eq_zero
      intro m'' _
      rw [if_neg]
      intro h
      exact hb (Prod.mk.inj h).2
    · simp
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h
    exact hr (Prod.mk.inj h).1
  · simp

end GPartA

section GPartA2

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k : ℕ} {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]

lemma gLawAt_nonneg (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P)
    (pR : ρ → ℝ) (hpR : IsProbVec pR) (π : GProt n k ρ M IA IB OA OB)
    (hπ : π.IsValid) (y : IB) (ω) : 0 ≤ gLawAt P pR π y ω := by
  unfold gLawAt
  exact mul_nonneg (mul_nonneg (hpR.1 _) (hπ.1 _ _ _)) (hNS.1 _ _ _ _)

lemma margA_nonneg (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA) :
    0 ≤ margA P a x := by
  unfold margA
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun b _ => hP.1 _ _ _ _)))

lemma gAlice_nonneg (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P)
    (pR : ρ → ℝ) (hpR : IsProbVec pR) (π : GProt n k ρ M IA IB OA OB)
    (hπ : π.IsValid) (hmarg0 : ∀ a x, 0 ≤ margA P a x) (ω) : 0 ≤ gAlice P pR π ω := by
  unfold gAlice
  exact mul_nonneg (mul_nonneg (hpR.1 _) (hmarg0 _ _)) (hπ.1 _ _ _)

lemma gLawAt_total (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P)
    (pR : ρ → ℝ) (hpR : IsProbVec pR) (π : GProt n k ρ M IA IB OA OB)
    (hπ : π.IsValid) (y : IB) : ∑ ω, gLawAt P pR π y ω = 1 := by
  unfold gLawAt
  rw [← hpR.2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Fintype.sum_prod_type]
  have : ∀ a, ∑ x : OB × M, pR r * π.chan r a x.2 * P a x.1 (π.fX r) y =
      pR r * ∑ b, P a b (π.fX r) y := by
    intro a
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (∑ m', pR r * π.chan r a m' * P a b (π.fX r) y) = pR r * P a b (π.fX r) y
    rw [show (∑ m', pR r * π.chan r a m' * P a b (π.fX r) y) =
        (pR r * P a b (π.fX r) y) * ∑ m', π.chan r a m' by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m' _ => ?_); ring, hπ.2 r a, mul_one]
  simp only [this]
  rw [← Finset.mul_sum]
  rw [show ∑ a, ∑ b, P a b (π.fX r) y = 1 from hNS.2.1 (π.fX r) y, mul_one]

theorem partA (P : Behavior IA IB OA OB) (hP : ContractionCriterion P)
    (pR : ρ → ℝ) (hpR : IsProbVec pR)
    (π : GProt n k ρ M IA IB OA OB) (hπ : π.IsValid) :
    mi (gAlice P pR π) (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
      mi (gAlice P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
  classical
  obtain ⟨hNS, hmarg, η, hη0, hηsum, hcontr⟩ := hP
  set q := gAlice P pR π with hq
  have hq0 : ∀ ω, 0 ≤ q ω := gAlice_nonneg P hNS pR hpR π hπ (fun a x => (hmarg a x).le)
  -- (1) I(R:B|M') ≤ I(B:M'|R) for each y
  have step1 : ∀ y, cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
      cmi (gLawAt P pR π y) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) := by
    intro y
    set p := gLawAt P pR π y with hp
    have hp0 : ∀ ω, 0 ≤ p ω := gLawAt_nonneg P hNS pR hpR π hπ y
    have hp1 : ∑ ω, p ω = 1 := gLawAt_total P hNS pR hpR π hπ y
    set g : OB → ℝ := fun b => ∑ a, P a b (Classical.arbitrary IA) y with hg
    have hg0 : ∀ b, 0 ≤ g b := fun b => Finset.sum_nonneg (fun a _ => hNS.1 _ _ _ _)
    have hg1 : ∑ b, g b = 1 := by
      rw [hg]; simp only
      rw [Finset.sum_comm]
      exact hNS.2.1 _ y
    have hRB : law p (fun ω => (ω.1, ω.2.2.1)) = fun t => pR t.1 * g t.2 := by
      funext t
      exact lawRB P hNS pR π hπ y t.1 t.2
    have hR : law p (fun ω => ω.1) = pR := by
      funext r
      have := law_comp p (fun ω => (ω.1, ω.2.2.1)) (fun w => w.1) r
      simp only at this
      rw [this, hRB, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp only [if_true]
        rw [← Finset.mul_sum, hg1, mul_one]
      · intro r' _ hr; apply Finset.sum_eq_zero; intro b _; rw [if_neg hr]
      · simp
    have hB : law p (fun ω => ω.2.2.1) = g := by
      funext b
      have := law_comp p (fun ω => (ω.1, ω.2.2.1)) (fun w => w.2) b
      simp only at this
      rw [this, hRB, Fintype.sum_prod_type_right, Finset.sum_eq_single b]
      · simp only [if_true]
        rw [← Finset.sum_mul, hpR.2, one_mul]
      · intro b' _ hb; apply Finset.sum_eq_zero; intro r _; rw [if_neg hb]
      · simp
    have hprod : ent p (fun ω => (ω.2.2.1, ω.1)) = ent p (fun ω => ω.1) + ent p (fun ω => ω.2.2.1) := by
      have e1 : ent p (fun ω => (ω.2.2.1, ω.1)) = ent p (fun ω => (ω.1, ω.2.2.1)) := by
        apply ent_equiv; intro ω ω'; simp only [Prod.mk.injEq]; tauto
      rw [e1]
      unfold ent
      rw [hRB, hR, hB]
      exact ent_prod pR g hpR.1 hg0 hpR.2 hg1
    have hsub := subadd p hp0 hp1 (fun ω => ω.2.2.1) (fun ω => ω.2.2.2)
    have e2 : ent p (fun ω => (ω.1, ω.2.2.2)) = ent p (fun ω => (ω.2.2.2, ω.1)) := by
      apply ent_equiv; intro ω ω'; simp only [Prod.mk.injEq]; tauto
    have e3 : ent p (fun ω => (ω.1, ω.2.2.1, ω.2.2.2)) = ent p (fun ω => (ω.2.2.1, ω.2.2.2, ω.1)) := by
      apply ent_equiv; intro ω ω'; simp only [Prod.mk.injEq]; tauto
    unfold cmi
    rw [e2, e3, hprod]
    linarith
  -- (2),(3) Γ forms
  have step2 : ∀ y, cmi (gLawAt P pR π y) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) =
      ∑ r, gap (fun m' b => ∑ a, pR r * π.chan r a m' * P a b (π.fX r) y) := by
    intro y
    rw [cmi_gap _ (gLawAt_nonneg P hNS pR hpR π hπ y)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    funext m' b
    exact lawL1 P pR π y b m' r
  have step3 : cmi q (fun ω => ω.2.1) (fun ω => ω.2.2) (fun ω => ω.1) =
      ∑ r, gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') := by
    rw [cmi_gap _ hq0]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    funext m' a
    exact lawL2 P pR π a m' r
  -- (4),(5) contraction
  have step4 : ∑ y, ∑ r, gap (fun m' b => ∑ a, pR r * π.chan r a m' * P a b (π.fX r) y) ≤
      ∑ r, gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    have hga : 0 ≤ gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') :=
      gap_nonneg _ (fun m' a => mul_nonneg (mul_nonneg (hpR.1 _) (hmarg _ _).le) (hπ.1 _ _ _))
    calc ∑ y, gap (fun m' b => ∑ a, pR r * π.chan r a m' * P a b (π.fX r) y)
        ≤ ∑ y, η (π.fX r) y * gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') := by
          apply Finset.sum_le_sum
          intro y _
          exact contr_gap P hNS hmarg η hcontr (π.fX r) y (pR r) (hpR.1 r)
            (fun m' a => π.chan r a m') (fun m' a => hπ.1 _ _ _) (fun a => hπ.2 r a)
      _ = (∑ y, η (π.fX r) y) * gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') := by
          rw [Finset.sum_mul]
      _ ≤ 1 * gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') :=
          mul_le_mul_of_nonneg_right (hηsum _) hga
      _ = gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') := one_mul _
  -- (6) chain identity
  have step6 : mi q (fun ω => ω.1) (fun ω => ω.2.2) + cmi q (fun ω => ω.2.1) (fun ω => ω.2.2) (fun ω => ω.1) =
      mi q (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
    have e1 : ent q (fun ω => (ω.2.1, ω.1)) = ent q (fun ω => (ω.1, ω.2.1)) := by
      apply ent_equiv; intro ω ω'; simp only [Prod.mk.injEq]; tauto
    have e2 : ent q (fun ω => (ω.2.1, ω.2.2, ω.1)) = ent q (fun ω => ((ω.1, ω.2.1), ω.2.2)) := by
      apply ent_equiv; intro ω ω'; simp only [Prod.mk.injEq]; tauto
    have e3 : ent q (fun ω => (ω.2.2, ω.1)) = ent q (fun ω => (ω.1, ω.2.2)) := by
      apply ent_equiv; intro ω ω'; simp only [Prod.mk.injEq]; tauto
    unfold mi cmi
    rw [e1, e2, e3]
    ring
  calc mi q (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2)
      ≤ mi q (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, cmi (gLawAt P pR π y) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) (fun ω => ω.1) := by
        have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => step1 y)
        linarith
    _ = mi q (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, ∑ r, gap (fun m' b => ∑ a, pR r * π.chan r a m' * P a b (π.fX r) y) := by
        rw [Finset.sum_congr rfl (fun y _ => step2 y)]
    _ ≤ mi q (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ r, gap (fun m' a => pR r * margA P a (π.fX r) * π.chan r a m') := by linarith
    _ = mi q (fun ω => ω.1) (fun ω => ω.2.2) + cmi q (fun ω => ω.2.1) (fun ω => ω.2.2) (fun ω => ω.1) := by
        rw [step3]
    _ = mi q (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := step6

end GPartA2

section Mono

variable {Ω α β γ δ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma mi_swap (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : mi p X Y = ent p Y - condEnt p Y X := by
  unfold mi condEnt
  rw [ent_equiv p (fun ω => (X ω, Y ω)) (fun ω => (Y ω, X ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
  ring

lemma mi_mono (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (f : α → δ) :
    mi p (fun ω => f (X ω)) Y ≤ mi p X Y := by
  rw [mi_swap, mi_swap]
  have := condEnt_coarsen p hp Y X f
  linarith

lemma cmi_swap (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi p X Y Z = condEnt p Y Z - condEnt p Y (fun ω => (X ω, Z ω)) := by
  unfold cmi condEnt
  rw [ent_equiv p (fun ω => (X ω, Y ω, Z ω)) (fun ω => (Y ω, X ω, Z ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
  ring

lemma cmi_mono (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : α → δ) :
    cmi p (fun ω => f (X ω)) Y Z ≤ cmi p X Y Z := by
  rw [cmi_swap, cmi_swap]
  have := condEnt_coarsen p hp Y (fun ω => (X ω, Z ω)) (fun w => (f w.1, w.2))
  simp only at this
  linarith

end Mono

section GPartB

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k : ℕ} {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]

lemma lawR_single (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (hπ : π.IsValid) (s : Fin n) :
    law (gLaw P pR π s) (fun ω => ω.1) = pR := by
  classical
  funext r
  unfold law gLaw
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp only [if_true]
    rw [Fintype.sum_prod_type]
    have : ∀ a, ∑ x : OB × M, pR r * π.chan r a x.2 * P a x.1 (π.fX r) (π.fY s x.2) =
        pR r * ∑ m', π.chan r a m' * margA P a (π.fX r) := by
      intro a
      rw [Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m' _ => ?_)
      show ∑ b, pR r * π.chan r a m' * P a b (π.fX r) (π.fY s m') = _
      rw [← Finset.mul_sum, sumB_eq_margA P hNS a (π.fX r) (π.fY s m')]
      ring
    simp only [this]
    rw [← Finset.mul_sum]
    have h2 : ∑ a, ∑ m', π.chan r a m' * margA P a (π.fX r) = 1 := by
      rw [← margA_rows P hNS (π.fX r)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_mul, hπ.2 r a, one_mul]
    rw [h2, mul_one]
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg hr]
  · simp

lemma lawR_alice (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (hπ : π.IsValid) :
    law (gAlice P pR π) (fun ω => ω.1) = pR := by
  classical
  funext r
  unfold law gAlice
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp only [if_true]
    rw [Fintype.sum_prod_type]
    have : ∀ a, ∑ m', pR r * margA P a (π.fX r) * π.chan r a m' = pR r * margA P a (π.fX r) := by
      intro a
      rw [← Finset.mul_sum, hπ.2 r a, mul_one]
    simp only [this]
    rw [← Finset.mul_sum, margA_rows P hNS (π.fX r), mul_one]
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg hr]
  · simp

lemma lawR_slcAt (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (y : IB) (m' : M) :
    law (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => ω.1) =
      law (slc (gAlice P pR π) (fun ω => ω.2.2) m') (fun ω => ω.1) := by
  classical
  funext r
  have hL : law (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => ω.1) r =
      ∑ a, pR r * margA P a (π.fX r) * π.chan r a m' := by
    unfold law slc gLawAt
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp only [if_true]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.mul_sum, sumB_eq_margA P hNS a (π.fX r) y]
      ring
    · intro r' _ hr
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg hr]
    · simp
  have hR : law (slc (gAlice P pR π) (fun ω => ω.2.2) m') (fun ω => ω.1) r =
      ∑ a, pR r * margA P a (π.fX r) * π.chan r a m' := by
    unfold law slc gAlice
    rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp only [if_true]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · intro r' _ hr
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg hr]
    · simp
  rw [hL, hR]

lemma slc_single_eq (P : Behavior IA IB OA OB) (pR : ρ → ℝ)
    (π : GProt n k ρ M IA IB OA OB) (s : Fin n) (m' : M) :
    slc (gLaw P pR π s) (fun ω => ω.2.2.2) m' =
      slc (gLawAt P pR π (π.fY s m')) (fun ω => ω.2.2.2) m' := by
  funext ω
  unfold slc gLaw gLawAt
  by_cases h : ω.2.2.2 = m'
  · rw [if_pos h, if_pos h, h]
  · rw [if_neg h, if_neg h]

end GPartB


section GPartB3

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k : ℕ} {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]

theorem partB_core (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (hmarg0 : ∀ a x, 0 ≤ margA P a x)
    (pR : ρ → ℝ) (hpR : IsProbVec pR)
    (π : GProt n k ρ M IA IB OA OB) (hπ : π.IsValid) (m' : M) :
    condEnt (slc (gAlice P pR π) (fun ω => ω.2.2) m') (fun ω => π.Rv ω.1) (fun _ => ()) -
        ∑ y, (condEnt (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1) (fun _ => ()) -
          condEnt (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1)) ≤
      ∑ s, condEnt (slc (gLawAt P pR π (π.fY s m')) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1 s)
        (fun ω => (ω.2.2.1, prefixOf (π.Rv ω.1) s)) := by
  classical
  set μ : IB → ρ × OA × OB × M → ℝ :=
    fun y => slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m' with hμ
  set ν := slc (gAlice P pR π) (fun ω => ω.2.2) m' with hν
  have hμ0 : ∀ y ω, 0 ≤ μ y ω := fun y => slc_nonneg _ (gLawAt_nonneg P hNS pR hpR π hπ y) _ _
  have hν0 : ∀ ω, 0 ≤ ν ω := slc_nonneg _ (gAlice_nonneg P hNS pR hpR π hπ hmarg0) _ _
  set J : IB → Fin n → ℝ := fun y s =>
    condEnt (μ y) (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) -
      condEnt (μ y) (fun ω => π.Rv ω.1 s) (fun ω => (ω.2.2.1, prefixOf (π.Rv ω.1) s)) with hJ
  have hJ0 : ∀ y s, 0 ≤ J y s := by
    intro y s
    have := condEnt_coarsen (μ y) (hμ0 y) (fun ω => π.Rv ω.1 s) (fun ω => (ω.2.2.1, prefixOf (π.Rv ω.1) s))
      (fun w => w.2)
    simp only at this
    rw [hJ]; simp only
    linarith
  have hνμ : ∀ y s, condEnt (μ y) (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) =
      condEnt ν (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) := by
    intro y s
    exact condEnt_R (μ y) ν (hμ0 y) hν0 (fun ω => ω.1) (fun ω => ω.1)
      (lawR_slcAt P hNS pR π y m') (fun r => π.Rv r s) (fun r => prefixOf (π.Rv r) s)
  have hsumJ : ∀ y, ∑ s, J y s = condEnt (μ y) (fun ω => π.Rv ω.1) (fun _ => ()) -
      condEnt (μ y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1) := by
    intro y
    rw [hJ]
    simp only
    rw [Finset.sum_sub_distrib, ← chain_unit, chain (μ y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1)]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    apply condEnt_equivZ
    intro ω ω'
    simp only [Prod.mk.injEq]
    tauto
  have hterm : ∀ s, condEnt (μ (π.fY s m')) (fun ω => π.Rv ω.1 s) (fun ω => (ω.2.2.1, prefixOf (π.Rv ω.1) s)) =
      condEnt ν (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) - J (π.fY s m') s := by
    intro s
    rw [hJ]
    simp only
    rw [hνμ]
    ring
  have hJle : ∀ s, J (π.fY s m') s ≤ ∑ y, J y s := fun s =>
    Finset.single_le_sum (f := fun y => J y s) (fun y _ => hJ0 y s) (Finset.mem_univ _)
  calc condEnt ν (fun ω => π.Rv ω.1) (fun _ => ()) -
        ∑ y, (condEnt (μ y) (fun ω => π.Rv ω.1) (fun _ => ()) - condEnt (μ y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1))
      = ∑ s, condEnt ν (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) - ∑ s, ∑ y, J y s := by
        rw [chain_unit, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl (fun y _ => (hsumJ y).symm)
    _ ≤ ∑ s, condEnt ν (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) - ∑ s, J (π.fY s m') s := by
        have := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hJle s)
        linarith
    _ = ∑ s, condEnt (μ (π.fY s m')) (fun ω => π.Rv ω.1 s) (fun ω => (ω.2.2.1, prefixOf (π.Rv ω.1) s)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun s _ => (hterm s).symm)

end GPartB3

section GPartB4

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k : ℕ} {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]

theorem partB (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P)
    (pR : ρ → ℝ) (hpR : IsProbVec pR)
    (π : GProt n k ρ M IA IB OA OB) (hπ : π.IsValid)
    (hA : mi (gAlice P pR π) (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
      mi (gAlice P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)) :
    ∑ s, cmi (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => π.fG s ω.2.2.2 ω.2.2.1)
        (fun ω => prefixOf (π.Rv ω.1) s) ≤
      mi (gAlice P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
  classical
  have hmarg0 : ∀ a x, 0 ≤ margA P a x := fun a x => margA_nonneg P hNS a x
  set q := gAlice P pR π with hq
  have hq0 : ∀ ω, 0 ≤ q ω := gAlice_nonneg P hNS pR hpR π hπ hmarg0
  have hps0 : ∀ s ω, 0 ≤ gLaw P pR π s ω := by
    intro s ω
    unfold gLaw
    exact mul_nonneg (mul_nonneg (hpR.1 _) (hπ.1 _ _ _)) (hNS.1 _ _ _ _)
  have hq1 : ∑ ω, q ω = 1 := by
    have := lawR_alice P hNS pR π hπ
    rw [← hpR.2, ← this]
    unfold law
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.sum_ite_eq]
    simp [hq]
  -- (B1) data processing
  have hB1 : ∀ s, cmi (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => π.fG s ω.2.2.2 ω.2.2.1)
      (fun ω => prefixOf (π.Rv ω.1) s) ≤
      condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) -
        condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => ((ω.2.2.2, ω.2.2.1), prefixOf (π.Rv ω.1) s)) := by
    intro s
    rw [cmi_eq]
    have := condEnt_coarsen (gLaw P pR π s) (hps0 s) (fun ω => π.Rv ω.1 s)
      (fun ω => ((ω.2.2.2, ω.2.2.1), prefixOf (π.Rv ω.1) s)) (fun w => (π.fG s w.1.1 w.1.2, w.2))
    simp only at this
    linarith
  -- (B2) the unconditional terms
  have hB2 : ∑ s, condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) =
      ent q (fun ω => π.Rv ω.1) := by
    have e1 : ∀ s, condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) =
        condEnt q (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) := by
      intro s
      exact condEnt_R _ q (hps0 s) hq0 (fun ω => ω.1) (fun ω => ω.1)
        (by rw [lawR_single P hNS pR π hπ s, lawR_alice P hNS pR π hπ]) (fun r => π.Rv r s) (fun r => prefixOf (π.Rv r) s)
    rw [Finset.sum_congr rfl (fun s _ => e1 s), ← chain_unit, condEnt_unit, ent_unit q hq1, sub_zero]
  -- (B3) the conditional terms
  have hB3 : condEnt q (fun ω => π.Rv ω.1) (fun ω => ω.2.2) -
      ∑ y, cmi (gLawAt P pR π y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
      ∑ s, condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => ((ω.2.2.2, ω.2.2.1), prefixOf (π.Rv ω.1) s)) := by
    have e1 : ∀ s, condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => ((ω.2.2.2, ω.2.2.1), prefixOf (π.Rv ω.1) s)) =
        ∑ m', condEnt (slc (gLawAt P pR π (π.fY s m')) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1 s)
          (fun ω => (ω.2.2.1, prefixOf (π.Rv ω.1) s)) := by
      intro s
      rw [condEnt_equivZ _ _ _ (fun ω => ((ω.2.2.1, prefixOf (π.Rv ω.1) s), ω.2.2.2)) (by
        intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
      rw [slice_sum _ (hps0 s)]
      refine Finset.sum_congr rfl (fun m' _ => ?_)
      rw [slc_single_eq]
    rw [Finset.sum_congr rfl (fun s _ => e1 s), Finset.sum_comm]
    have e2 : condEnt q (fun ω => π.Rv ω.1) (fun ω => ω.2.2) =
        ∑ m', condEnt (slc q (fun ω => ω.2.2) m') (fun ω => π.Rv ω.1) (fun _ => ()) := by
      rw [← slice_sum q hq0]
      apply condEnt_equivZ
      intro ω ω'; simp
    have e3 : ∀ y, cmi (gLawAt P pR π y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) =
        ∑ m', (condEnt (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1) (fun _ => ()) -
          condEnt (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1)) := by
      intro y
      have h0 := gLawAt_nonneg P hNS pR hpR π hπ y
      rw [cmi_eq, Finset.sum_sub_distrib, ← slice_sum _ h0, ← slice_sum _ h0]
      congr 1
      apply condEnt_equivZ
      intro ω ω'; simp
    rw [e2]
    simp only [e3]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y m' => condEnt (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1) (fun _ => ()) -
          condEnt (slc (gLawAt P pR π y) (fun ω => ω.2.2.2) m') (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1))]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro m' _
    exact partB_core P hNS hmarg0 pR hpR π hπ m'
  -- assemble
  have hmi : mi q (fun ω => π.Rv ω.1) (fun ω => ω.2.2) =
      ent q (fun ω => π.Rv ω.1) - condEnt q (fun ω => π.Rv ω.1) (fun ω => ω.2.2) := by
    unfold mi condEnt; ring
  calc ∑ s, cmi (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => π.fG s ω.2.2.2 ω.2.2.1)
        (fun ω => prefixOf (π.Rv ω.1) s)
      ≤ ∑ s, (condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => prefixOf (π.Rv ω.1) s) -
          condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s) (fun ω => ((ω.2.2.2, ω.2.2.1), prefixOf (π.Rv ω.1) s))) :=
        Finset.sum_le_sum (fun s _ => hB1 s)
    _ = ent q (fun ω => π.Rv ω.1) - ∑ s, condEnt (gLaw P pR π s) (fun ω => π.Rv ω.1 s)
          (fun ω => ((ω.2.2.2, ω.2.2.1), prefixOf (π.Rv ω.1) s)) := by
        rw [Finset.sum_sub_distrib, hB2]
    _ ≤ ent q (fun ω => π.Rv ω.1) - (condEnt q (fun ω => π.Rv ω.1) (fun ω => ω.2.2) -
          ∑ y, cmi (gLawAt P pR π y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2)) := by
        linarith
    _ = mi q (fun ω => π.Rv ω.1) (fun ω => ω.2.2) +
          ∑ y, cmi (gLawAt P pR π y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) := by
        rw [hmi]; ring
    _ ≤ mi q (fun ω => ω.1) (fun ω => ω.2.2) +
          ∑ y, cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) := by
        have h1 := mi_mono q hq0 (fun ω => ω.1) (fun ω => ω.2.2) π.Rv
        have h2 : ∀ y, cmi (gLawAt P pR π y) (fun ω => π.Rv ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
            cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) := fun y =>
          cmi_mono _ (gLawAt_nonneg P hNS pR hpR π hπ y) (fun ω => ω.1) (fun ω => ω.2.2.1)
            (fun ω => ω.2.2.2) π.Rv
        have h3 := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => h2 y)
        linarith
    _ ≤ mi q (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := hA

end GPartB4

section Transport

variable {Ω Ω' α β γ : Type} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma law_transport (e : Ω ≃ Ω') (p : Ω → ℝ) (q : Ω' → ℝ) (hpq : ∀ ω, q (e ω) = p ω)
    (W : Ω → α) (W' : Ω' → α) (hW : ∀ ω, W' (e ω) = W ω) : law p W = law q W' := by
  funext a
  unfold law
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [hW, hpq]

lemma ent_transport (e : Ω ≃ Ω') (p : Ω → ℝ) (q : Ω' → ℝ) (hpq : ∀ ω, q (e ω) = p ω)
    (W : Ω → α) (W' : Ω' → α) (hW : ∀ ω, W' (e ω) = W ω) : ent p W = ent q W' := by
  unfold ent
  rw [law_transport e p q hpq W W' hW]

lemma cmi_transport (e : Ω ≃ Ω') (p : Ω → ℝ) (q : Ω' → ℝ) (hpq : ∀ ω, q (e ω) = p ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (X' : Ω' → α) (Y' : Ω' → β) (Z' : Ω' → γ)
    (hX : ∀ ω, X' (e ω) = X ω) (hY : ∀ ω, Y' (e ω) = Y ω) (hZ : ∀ ω, Z' (e ω) = Z ω) :
    cmi p X Y Z = cmi q X' Y' Z' := by
  unfold cmi
  rw [ent_transport e p q hpq (fun ω => (X ω, Z ω)) (fun ω => (X' ω, Z' ω)) (by intro ω; simp [hX, hZ]),
    ent_transport e p q hpq (fun ω => (Y ω, Z ω)) (fun ω => (Y' ω, Z' ω)) (by intro ω; simp [hY, hZ]),
    ent_transport e p q hpq (fun ω => (X ω, Y ω, Z ω)) (fun ω => (X' ω, Y' ω, Z' ω))
      (by intro ω; simp [hX, hY, hZ]),
    ent_transport e p q hpq Z Z' hZ]

lemma mi_transport (e : Ω ≃ Ω') (p : Ω → ℝ) (q : Ω' → ℝ) (hpq : ∀ ω, q (e ω) = p ω)
    (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (hX : ∀ ω, X' (e ω) = X ω) (hY : ∀ ω, Y' (e ω) = Y ω) :
    mi p X Y = mi q X' Y' := by
  unfold mi
  rw [ent_transport e p q hpq X X' hX, ent_transport e p q hpq Y Y' hY,
    ent_transport e p q hpq (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) (by intro ω; simp [hX, hY])]

/-- Markov property: if the conditional law of `Y` given `X` depends only on `g X`, then
conditioning on `X` or on `g X` gives the same conditional entropy. -/
lemma condEnt_markov (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → β) (X : Ω → α) (g : α → γ)
    (c : α → ℝ) (hc : ∀ x, 0 ≤ c x) (K : β → γ → ℝ)
    (hlaw : ∀ y x, law p (fun ω => (Y ω, X ω)) (y, x) = c x * K y (g x)) :
    condEnt p Y X = condEnt p Y (fun ω => g (X ω)) := by
  classical
  rw [condEnt_gam p hp, condEnt_gam p hp]
  have h1 : ∀ x, Gam (fun y => law p (fun ω => (Y ω, X ω)) (y, x)) = c x * Gam (fun y => K y (g x)) := by
    intro x
    simp only [hlaw]
    exact Gam_smul _ _ (hc x)
  have h2 : law p (fun ω => (Y ω, g (X ω))) = fun t =>
      ∑ x ∈ Finset.univ.filter (fun x => g x = t.2), c x * K t.1 t.2 := by
    funext t
    obtain ⟨y, z'⟩ := t
    have := law_comp p (fun ω => (Y ω, X ω)) (fun w => (w.1, g w.2)) (y, z')
    simp only at this
    rw [this, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : g x = z'
      · simp only [hx, if_true, hlaw]
      · have : ¬ ((y, g x) = (y, z')) := fun h => hx (Prod.mk.inj h).2
        simp [hx]
    · intro y' _ hy
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      intro h
      exact hy (Prod.mk.inj h).1
    · simp
  rw [h2]
  simp only [h1]
  have h3 : ∀ z, Gam (fun y => ∑ x ∈ Finset.univ.filter (fun x => g x = z), c x * K y z) =
      (∑ x ∈ Finset.univ.filter (fun x => g x = z), c x) * Gam (fun y => K y z) := by
    intro z
    simp only [← Finset.sum_mul]
    exact Gam_smul _ _ (Finset.sum_nonneg (fun x _ => hc x))
  simp only [h3]
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => c x * Gam (fun y => K y (g x)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [(Finset.mem_filter.mp hx).2]

end Transport

section Indep

variable {J Ω₁ α β : Type} [Fintype J] [Fintype Ω₁] [Fintype α] [Fintype β]
  [DecidableEq J] [DecidableEq α] [DecidableEq β]

lemma law_prod (w : J → ℝ) (q : Ω₁ → ℝ) {γ : Type} [Fintype γ] [DecidableEq γ] (W : Ω₁ → γ) (j : J) (v : γ) :
    law (fun t : J × Ω₁ => w t.1 * q t.2) (fun t => (t.1, W t.2)) (j, v) = w j * law q W v := by
  unfold law
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases h : W ω = v
    · simp [h]
    · have : ¬ ((j, W ω) = (j, v)) := fun h' => h (Prod.mk.inj h').2
      simp [h]
  · intro j' _ hj
    apply Finset.sum_eq_zero
    intro ω _
    rw [if_neg]
    intro h
    exact hj (Prod.mk.inj h).1
  · simp

lemma mi_prod_indep (w : J → ℝ) (hw : IsProbVec w) (q : Ω₁ → ℝ) (hq0 : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    (X : Ω₁ → α) (Y : Ω₁ → β) :
    mi (fun t : J × Ω₁ => w t.1 * q t.2) (fun t => X t.2) (fun t => (t.1, Y t.2)) = mi q X Y := by
  set p := fun t : J × Ω₁ => w t.1 * q t.2 with hp
  have hlawnn : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (W : Ω₁ → γ) (v : γ), 0 ≤ law q W v :=
    fun W v => law_nonneg q hq0 W v
  have hlaw1 : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (W : Ω₁ → γ), ∑ v, law q W v = 1 := by
    intro γ _ _ W
    unfold law
    rw [Finset.sum_comm]
    rw [← hq1]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  -- H(X ∘ snd) = H(X)
  have e1 : ent p (fun t => X t.2) = ent q X := by
    unfold ent
    congr 1
    funext x
    unfold law
    rw [Fintype.sum_prod_type]
    have : ∀ j, ∑ ω, (if X (j, ω).2 = x then p (j, ω) else 0) = w j * ∑ ω, (if X ω = x then q ω else 0) := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      simp only [hp]
      split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_mul, hw.2, one_mul]
  -- H(J, Y) = H(w) + H(Y)
  have e2 : ent p (fun t => (t.1, Y t.2)) = FuchsVdGraaf.entropy w + ent q Y := by
    unfold ent
    have : law p (fun t => (t.1, Y t.2)) = fun u => w u.1 * law q Y u.2 := by
      funext u
      exact law_prod w q Y u.1 u.2
    rw [this]
    exact ent_prod w (law q Y) hw.1 (hlawnn Y) hw.2 (hlaw1 Y)
  -- H(X, (J, Y)) = H(w) + H(X, Y)
  have e3 : ent p (fun t => (X t.2, (t.1, Y t.2))) = FuchsVdGraaf.entropy w + ent q (fun ω => (X ω, Y ω)) := by
    rw [ent_equiv p (fun t => (X t.2, (t.1, Y t.2))) (fun t => (t.1, (X t.2, Y t.2))) (by
      intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
    unfold ent
    have : law p (fun t => (t.1, (X t.2, Y t.2))) = fun u => w u.1 * law q (fun ω => (X ω, Y ω)) u.2 := by
      funext u
      exact law_prod w q (fun ω => (X ω, Y ω)) u.1 u.2
    rw [this]
    exact ent_prod w _ hw.1 (hlawnn _) hw.2 (hlaw1 _)
  unfold mi
  rw [e1, e2, e3]
  ring

end Indep

section Cor1

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

lemma inputOf_one {I O : Type} [Nonempty I] (σ : Strategy 1 I O) (o : Fin 1 → O) (l : Fin 1) :
    Strategy.inputOf σ o l = (σ []).2 := by
  unfold Strategy.inputOf
  have h : ∃ i : Fin 1, (Strategy.step σ o i).1 = l := ⟨0, Subsingleton.elim _ _⟩
  rw [dif_pos h]
  have : h.choose = 0 := Subsingleton.elim _ _
  rw [this]
  rfl

lemma recX_one {n k d d' : ℕ} (π : Protocol n k 1 d d' IA IB OA OB) (i : Fin π.KA)
    (r : Fin n → Fin k) (a : Fin 1 → OA) : π.recX i r a = fun _ => π.alice i r [] := by
  funext t
  have ht : (t : ℕ) = 0 := by have := t.isLt; omega
  unfold Protocol.recX Strategy.record Strategy.step
  rw [ht]
  rfl

lemma fin1_eta {O : Type} (a : Fin 1 → O) : (fun _ => a 0) = a := by
  funext l
  rw [Subsingleton.elim l 0]

variable {n k d d' : ℕ}

noncomputable def G1 (π : Protocol n k 1 d d' IA IB OA OB) :
    GProt n k (Fin π.KA × (Fin n → Fin k)) (Fin π.KB × Fin d') IA IB OA OB where
  fX := fun t => (π.alice t.1 t.2 []).2
  fY := fun s m => (π.bob m.1 s m.2 []).2
  fG := fun s m b => π.guess m.1 s m.2 (fun _ => b)
  chan := fun t a m => π.wB m.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 (fun _ => a)) (fun _ => a)) m.2
  Rv := fun t => t.2

lemma G1_valid (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) : (G1 π).IsValid := by
  obtain ⟨hwA, hwB, -, -, hch0, hch1⟩ := hπ
  refine ⟨fun t a m => mul_nonneg (hwB.1 _) (hch0 _ _), fun t a => ?_⟩
  simp only [G1]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hch1, mul_one]
  exact hwB.2

lemma pρ_prob (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) (pR : (Fin n → Fin k) → ℝ)
    (hpR : IsProbVec pR) : IsProbVec (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2) := by
  refine ⟨fun t => mul_nonneg (hπ.1.1 _) (hpR.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hpR.2, mul_one]
  exact hπ.1.2

def e1 (π : Protocol n k 1 d d' IA IB OA OB) :
    GenΩ π ≃ (Fin π.KA × (Fin n → Fin k)) × OA × OB × (Fin π.KB × Fin d') where
  toFun ω := ((ω.1, ω.2.2.1), ω.2.2.2.1 0, ω.2.2.2.2.1 0, (ω.2.1, ω.2.2.2.2.2))
  invFun t := (t.1.1, t.2.2.2.1, t.1.2, fun _ => t.2.1, fun _ => t.2.2.1, t.2.2.2.2)
  left_inv ω := by
    obtain ⟨i, j, r, a, b, m⟩ := ω
    simp only [fin1_eta]
  right_inv t := rfl

lemma genLaw_e1 (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k 1 d d' IA IB OA OB) (s : Fin n) (ω : GenΩ π) :
    gLaw P (fun t => π.wA t.1 * pR t.2) (G1 π) s (e1 π ω) = genLaw (fun _ : Fin 1 => P) pR π s ω := by
  obtain ⟨i, j, r, a, b, m⟩ := ω
  simp only [gLaw, genLaw, G1, e1, Equiv.coe_fn_mk, fin1_eta, Fin.prod_univ_one, inputOf_one]
  ring

end Cor1

section Cor1b

lemma mi_equivX {Ω α α' β : Type} [Fintype Ω] [Fintype α] [Fintype α'] [Fintype β]
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] (p : Ω → ℝ) (X : Ω → α) (X' : Ω → α') (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') : mi p X Y = mi p X' Y := by
  unfold mi
  rw [ent_equiv p X X' h, ent_equiv p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; rw [h ω ω'])]

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k d d' : ℕ}

def e3 (π : Protocol n k 1 d d' IA IB OA OB) :
    (Fin π.KA × (Fin n → Fin k)) × OA × (Fin π.KB × Fin d') ≃
      Fin π.KB × ((Fin π.KA × (Fin n → Fin k)) × OA × Fin d') where
  toFun t := (t.2.2.1, (t.1, t.2.1, t.2.2.2))
  invFun v := (v.2.1, v.2.2.1, (v.1, v.2.2.2))
  left_inv t := rfl
  right_inv v := rfl

def e2 (π : Protocol n k 1 d d' IA IB OA OB) :
    Fin π.KA × (Fin n → Fin k) × (Fin 1 → OA) × Fin d' ≃ (Fin π.KA × (Fin n → Fin k)) × OA × Fin d' where
  toFun ω := ((ω.1, ω.2.1), ω.2.2.1 0, ω.2.2.2)
  invFun u := (u.1.1, u.1.2, fun _ => u.2.1, u.2.2)
  left_inv ω := by
    obtain ⟨i, r, a, m⟩ := ω
    simp only [fin1_eta]
  right_inv u := rfl

noncomputable def Qa (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k 1 d d' IA IB OA OB) : (Fin π.KA × (Fin n → Fin k)) × OA × Fin d' → ℝ :=
  fun u => π.wA u.1.1 * pR u.1.2 * margA P u.2.1 ((π.alice u.1.1 u.1.2 []).2) *
    π.chan (π.enc u.1.2 (π.recX u.1.1 u.1.2 (fun _ => u.2.1)) (fun _ => u.2.1)) u.2.2

theorem rhs_eq (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (hmarg0 : ∀ a x, 0 ≤ margA P a x)
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) :
    mi (gAlice P (fun t => π.wA t.1 * pR t.2) (G1 π)) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) =
      mi (genAliceLaw (fun _ : Fin 1 => P) pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1))
        (fun ω => ω.2.2.2) := by
  classical
  obtain ⟨hwA, hwB, -, -, hch0, hch1⟩ := hπ
  have hQ0 : ∀ u, 0 ≤ Qa P pR π u := fun u =>
    mul_nonneg (mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _)) (hmarg0 _ _)) (hch0 _ _)
  have hQ1 : ∑ u, Qa P pR π u = 1 := by
    unfold Qa
    rw [Fintype.sum_prod_type]
    have : ∀ t : Fin π.KA × (Fin n → Fin k), ∑ v : OA × Fin d', π.wA t.1 * pR t.2 *
        margA P v.1 ((π.alice t.1 t.2 []).2) *
        π.chan (π.enc t.2 (π.recX t.1 t.2 (fun _ => v.1)) (fun _ => v.1)) v.2 = π.wA t.1 * pR t.2 := by
      intro t
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hch1, mul_one]
      rw [margA_rows P hNS, mul_one]
    simp only [this]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hpR.2, mul_one]
    exact hwA.2
  -- (b) transport to the product space
  have hb : mi (gAlice P (fun t => π.wA t.1 * pR t.2) (G1 π)) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) =
      mi (fun v : Fin π.KB × ((Fin π.KA × (Fin n → Fin k)) × OA × Fin d') => π.wB v.1 * Qa P pR π v.2)
        (fun v => (v.2.1, v.2.2.1)) (fun v => (v.1, v.2.2.2)) := by
    apply mi_transport (e3 π)
    · intro t
      obtain ⟨⟨i, r⟩, a, ⟨j, m⟩⟩ := t
      simp only [e3, Equiv.coe_fn_mk, gAlice, G1, Qa]
      ring
    · intro t; rfl
    · intro t; rfl
  -- (c) independence of Bob's randomness
  have hc := mi_prod_indep π.wB hwB (Qa P pR π) hQ0 hQ1 (fun u => (u.1, u.2.1)) (fun u => u.2.2)
  -- (d) transport to Alice's general law
  have hd : mi (genAliceLaw (fun _ : Fin 1 => P) pR π) (fun ω => ((ω.1, ω.2.1), ω.2.2.1 0)) (fun ω => ω.2.2.2) =
      mi (Qa P pR π) (fun u => (u.1, u.2.1)) (fun u => u.2.2) := by
    apply mi_transport (e2 π)
    · intro ω
      obtain ⟨i, r, a, m⟩ := ω
      simp only [e2, Equiv.coe_fn_mk, genAliceLaw, Qa, fin1_eta, Fin.prod_univ_one, inputOf_one]
      ring
    · intro ω; rfl
    · intro ω; rfl
  -- (e) re-encoding (i, r, a) ↔ ((i, r), a 0)
  have he : mi (genAliceLaw (fun _ : Fin 1 => P) pR π) (fun ω => ((ω.1, ω.2.1), ω.2.2.1 0)) (fun ω => ω.2.2.2) =
      mi (genAliceLaw (fun _ : Fin 1 => P) pR π) (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun ω => ω.2.2.2) := by
    have key : ∀ (a a' : Fin 1 → OA), a 0 = a' 0 ↔ a = a' := by
      intro a a'
      constructor
      · intro h; rw [← fin1_eta a, ← fin1_eta a', h]
      · intro h; rw [h]
    apply mi_equivX
    intro ω ω'
    simp only [Prod.mk.injEq, key]
    tauto
  -- (f) Markov: M' depends on (i, r, a) only through (r, x, a)
  have hf : mi (genAliceLaw (fun _ : Fin 1 => P) pR π) (fun ω => (ω.1, ω.2.1, ω.2.2.1)) (fun ω => ω.2.2.2) =
      mi (genAliceLaw (fun _ : Fin 1 => P) pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1))
        (fun ω => ω.2.2.2) := by
    rw [mi_swap, mi_swap]
    congr 1
    have hp0 : ∀ ω, 0 ≤ genAliceLaw (fun _ : Fin 1 => P) pR π ω := by
      intro ω
      unfold genAliceLaw
      refine mul_nonneg (mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _)) (hch0 _ _)) ?_
      exact Finset.prod_nonneg (fun l _ => (hmarg0 _ _))
    refine condEnt_markov _ hp0 (fun ω => ω.2.2.2) (fun ω => (ω.1, ω.2.1, ω.2.2.1))
      (fun x => (x.2.1, π.recX x.1 x.2.1 x.2.2, x.2.2))
      (fun x => π.wA x.1 * pR x.2.1 * ∏ l, margA P (x.2.2 l) (Strategy.inputOf (π.alice x.1 x.2.1) x.2.2 l))
      (fun x => mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _)) (Finset.prod_nonneg (fun l _ => (hmarg0 _ _))))
      (fun m' z => π.chan (π.enc z.1 z.2.1 z.2.2) m') ?_
    intro m' x
    obtain ⟨i, r, a⟩ := x
    unfold law
    rw [Finset.sum_eq_single (i, r, a, m')]
    · simp only [if_true]
      unfold genAliceLaw
      ring
    · intro ω _ hω
      rw [if_neg]
      intro h
      apply hω
      obtain ⟨i', r', a', m''⟩ := ω
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
    · simp
  rw [hb, hc, ← hd, he, hf]

theorem cor1_gen (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P)
    (hPA : ∀ (n k : ℕ) (ρ M : Type) [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]
      (pR : ρ → ℝ) (π : GProt n k ρ M IA IB OA OB), IsProbVec pR → π.IsValid →
      mi (gAlice P pR π) (fun ω => ω.1) (fun ω => ω.2.2) +
          ∑ y, cmi (gLawAt P pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
        mi (gAlice P pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2))
    (n : ℕ) : SatisfiesIC n (fun _ : Fin 1 => P) := by
  intro k d d' pR π hpR hπ
  have hmarg0 : ∀ a x, 0 ≤ margA P a x := fun a x => margA_nonneg P hNS a x
  unfold genLHS genRHS
  have hL : ∀ s, cmi (genLaw (fun _ : Fin 1 => P) pR π s) (fun ω => ω.2.2.1 s)
      (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun ω => prefixOf ω.2.2.1 s) =
      cmi (gLaw P (fun t => π.wA t.1 * pR t.2) (G1 π) s) (fun ω => (G1 π).Rv ω.1 s)
        (fun ω => (G1 π).fG s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf ((G1 π).Rv ω.1) s) := by
    intro s
    apply cmi_transport (e1 π) _ _ (genLaw_e1 P pR π s)
    · intro ω; rfl
    · intro ω
      obtain ⟨i, j, r, a, b, m⟩ := ω
      simp only [G1, e1, Equiv.coe_fn_mk, fin1_eta]
    · intro ω; rfl
  rw [Finset.sum_congr rfl (fun s _ => hL s)]
  refine le_trans (partB P hNS _ (pρ_prob π hπ pR hpR) (G1 π) (G1_valid π hπ)
    (hPA n k _ _ _ (G1 π) (pρ_prob π hπ pR hpR) (G1_valid π hπ))) ?_
  rw [rhs_eq P hNS hmarg0 pR hpR π hπ]

theorem cor1 (P : Behavior IA IB OA OB) (hP : ContractionCriterion P) (n : ℕ) :
    SatisfiesIC n (fun _ : Fin 1 => P) :=
  cor1_gen P hP.1 (fun n k ρ M _ _ _ _ pR π hpR hπ => partA P hP pR hpR π hπ) n

end Cor1b

section Det

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma condEnt_const (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (B : Ω → β) (Z : Ω → γ) (b0 : β)
    (hB : ∀ ω, p ω ≠ 0 → B ω = b0) :
    condEnt p X (fun ω => (B ω, Z ω)) = condEnt p X Z := by
  rw [condEnt_gam p hp, condEnt_gam p hp, Fintype.sum_prod_type, Finset.sum_eq_single b0]
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    congr 1
    funext x
    unfold law
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    by_cases h0 : p ω = 0
    · simp [h0]
    · have := hB ω h0
      by_cases h1 : X ω = x <;> by_cases h2 : Z ω = z <;> simp [h1, h2, this]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro z _
    have : (fun x => law p (fun ω => (X ω, B ω, Z ω)) (x, b, z)) = fun _ => 0 := by
      funext x
      unfold law
      apply Finset.sum_eq_zero
      intro ω _
      by_cases h0 : p ω = 0
      · simp [h0]
      · have := hB ω h0
        rw [if_neg]
        intro h
        apply hb
        rw [← this]
        exact ((Prod.mk.inj (Prod.mk.inj h).2).1).symm
    rw [this]
    unfold Gam
    simp
  · simp

end Det

section DetBox

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

lemma det_NS (al : IA → OA) (be : IB → OB) :
    IsNonSignaling (detBehavior al be) := by
  classical
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · unfold detBehavior
    split_ifs <;> norm_num
  · unfold detBehavior
    rw [Finset.sum_eq_single (al x)]
    · rw [Finset.sum_eq_single (be y)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
    · simp
  · unfold detBehavior
    rw [Finset.sum_eq_single (al x), Finset.sum_eq_single (al x')]
    · simp
    · intro a _ ha; simp [ha]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  · unfold detBehavior
    rw [Finset.sum_eq_single (be y), Finset.sum_eq_single (be y')]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem det_partA (al : IA → OA) (be : IB → OB) (n k : ℕ) (ρ M : Type)
    [Fintype ρ] [DecidableEq ρ] [Fintype M] [DecidableEq M]
    (pR : ρ → ℝ) (π : GProt n k ρ M IA IB OA OB) (hpR : IsProbVec pR) (hπ : π.IsValid) :
    mi (gAlice (detBehavior al be) pR π) (fun ω => ω.1) (fun ω => ω.2.2) +
        ∑ y, cmi (gLawAt (detBehavior al be) pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.2.2) ≤
      mi (gAlice (detBehavior al be) pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
  have hNS := det_NS al be
  have hz : ∀ y, cmi (gLawAt (detBehavior al be) pR π y) (fun ω => ω.1) (fun ω => ω.2.2.1)
      (fun ω => ω.2.2.2) = 0 := by
    intro y
    rw [cmi_eq, condEnt_const _ (gLawAt_nonneg _ hNS pR hpR π hπ y) _ _ _ (be y)]
    · ring
    · intro ω hω
      by_contra hb
      apply hω
      unfold gLawAt detBehavior
      simp [hb]
  simp only [hz, Finset.sum_const_zero, add_zero]
  exact mi_mono _ (gAlice_nonneg _ hNS pR hpR π hπ (fun a x => margA_nonneg _ hNS a x))
    (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) (fun t => t.1)

theorem cor1_det (al : IA → OA) (be : IB → OB) (n : ℕ) :
    SatisfiesIC n (fun _ : Fin 1 => detBehavior al be) :=
  cor1_gen _ (det_NS al be) (fun n k ρ M _ _ _ _ pR π hpR hπ => det_partA al be n k ρ M pR π hpR hπ) n

end DetBox

section ConvexG



variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma law_mix (lam : ℝ) (p1 p0 : Ω → ℝ) {δ : Type} [Fintype δ] [DecidableEq δ] (W : Ω → δ) (w : δ) :
    law (fun ω => lam * p1 ω + (1 - lam) * p0 ω) W w = lam * law p1 W w + (1 - lam) * law p0 W w := by
  unfold law
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  split_ifs <;> ring

lemma condEnt_mix_ge (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (p1 p0 : Ω → ℝ) (hp1 : ∀ ω, 0 ≤ p1 ω)
    (hp0 : ∀ ω, 0 ≤ p0 ω) (X : Ω → α) (Y : Ω → β) :
    lam * condEnt p1 X Y + (1 - lam) * condEnt p0 X Y ≤
      condEnt (fun ω => lam * p1 ω + (1 - lam) * p0 ω) X Y := by
  have hmix0 : ∀ ω, 0 ≤ lam * p1 ω + (1 - lam) * p0 ω := fun ω =>
    add_nonneg (mul_nonneg h0 (hp1 ω)) (mul_nonneg (by linarith) (hp0 ω))
  rw [condEnt_gam _ hp1, condEnt_gam _ hp0, condEnt_gam _ hmix0, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  simp only [law_mix]
  rw [← Gam_smul _ lam h0, ← Gam_smul _ (1 - lam) (by linarith)]
  exact Gam_add _ _ (fun x => mul_nonneg h0 (law_nonneg _ hp1 _ _))
    (fun x => mul_nonneg (by linarith) (law_nonneg _ hp0 _ _))

lemma condEnt_mix_eq (lam : ℝ) (p1 p0 : Ω → ℝ) (hp1 : ∀ ω, 0 ≤ p1 ω) (hp0 : ∀ ω, 0 ≤ p0 ω)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (X : Ω → α) (Y : Ω → β)
    (hlaw : law p1 (fun ω => (X ω, Y ω)) = law p0 (fun ω => (X ω, Y ω))) :
    condEnt (fun ω => lam * p1 ω + (1 - lam) * p0 ω) X Y =
      lam * condEnt p1 X Y + (1 - lam) * condEnt p0 X Y := by
  have hmix0 : ∀ ω, 0 ≤ lam * p1 ω + (1 - lam) * p0 ω := fun ω =>
    add_nonneg (mul_nonneg h0 (hp1 ω)) (mul_nonneg (by linarith) (hp0 ω))
  have hl : law (fun ω => lam * p1 ω + (1 - lam) * p0 ω) (fun ω => (X ω, Y ω)) =
      law p1 (fun ω => (X ω, Y ω)) := by
    funext w
    rw [law_mix, hlaw]
    ring
  rw [condEnt_congr _ p1 hmix0 hp1 X Y X Y hl, condEnt_congr p0 p1 hp0 hp1 X Y X Y hlaw.symm]
  ring

lemma cmi_convex (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (p1 p0 : Ω → ℝ) (hp1 : ∀ ω, 0 ≤ p1 ω)
    (hp0 : ∀ ω, 0 ≤ p0 ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hlaw : law p1 (fun ω => (X ω, Z ω)) = law p0 (fun ω => (X ω, Z ω))) :
    cmi (fun ω => lam * p1 ω + (1 - lam) * p0 ω) X Y Z ≤
      lam * cmi p1 X Y Z + (1 - lam) * cmi p0 X Y Z := by
  rw [cmi_eq, cmi_eq, cmi_eq, condEnt_mix_eq lam p1 p0 hp1 hp0 h0 h1 X Z hlaw]
  have := condEnt_mix_ge lam h0 h1 p1 p0 hp1 hp0 X (fun ω => (Y ω, Z ω))
  linarith

/-- Concavity of `I(W : M)` in the law when the conditional law of `M` given `W` is fixed. -/
lemma mi_concave (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (q1 q0 : Ω → ℝ) (hq1 : ∀ ω, 0 ≤ q1 ω)
    (hq0 : ∀ ω, 0 ≤ q0 ω) (hq1s : ∑ ω, q1 ω = 1) (hq0s : ∑ ω, q0 ω = 1) (W : Ω → α) (M : Ω → β)
    (c1 c0 : α → ℝ) (hc1 : ∀ w, 0 ≤ c1 w) (hc0 : ∀ w, 0 ≤ c0 w) (K : β → α → ℝ)
    (hL1 : ∀ m w, law q1 (fun ω => (M ω, W ω)) (m, w) = c1 w * K m w)
    (hL0 : ∀ m w, law q0 (fun ω => (M ω, W ω)) (m, w) = c0 w * K m w) :
    lam * mi q1 W M + (1 - lam) * mi q0 W M ≤ mi (fun ω => lam * q1 ω + (1 - lam) * q0 ω) W M := by
  have hmix0 : ∀ ω, 0 ≤ lam * q1 ω + (1 - lam) * q0 ω := fun ω =>
    add_nonneg (mul_nonneg h0 (hq1 ω)) (mul_nonneg (by linarith) (hq0 ω))
  rw [mi_swap, mi_swap, mi_swap]
  -- conditional entropy is linear
  have hce : condEnt (fun ω => lam * q1 ω + (1 - lam) * q0 ω) M W =
      lam * condEnt q1 M W + (1 - lam) * condEnt q0 M W := by
    rw [condEnt_gam _ hq1, condEnt_gam _ hq0, condEnt_gam _ hmix0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [law_mix, hL1, hL0]
    have hK0 : ∀ m, 0 ≤ K m w ∨ (c1 w = 0 ∧ c0 w = 0) := by
      intro m
      by_cases hc : c1 w = 0 ∧ c0 w = 0
      · exact Or.inr hc
      · left
        rcases not_and_or.mp hc with hc' | hc'
        · have := law_nonneg q1 hq1 (fun ω => (M ω, W ω)) (m, w)
          rw [hL1] at this
          exact nonneg_of_mul_nonneg_right (by linarith) (lt_of_le_of_ne (hc1 w) (Ne.symm hc'))
        · have := law_nonneg q0 hq0 (fun ω => (M ω, W ω)) (m, w)
          rw [hL0] at this
          exact nonneg_of_mul_nonneg_right (by linarith) (lt_of_le_of_ne (hc0 w) (Ne.symm hc'))
    by_cases hc : c1 w = 0 ∧ c0 w = 0
    · simp [hc.1, hc.2, Gam]
    · have hK : ∀ m, 0 ≤ K m w := fun m => (hK0 m).resolve_right hc
      have e1 : (fun m => lam * (c1 w * K m w) + (1 - lam) * (c0 w * K m w)) =
          fun m => (lam * c1 w + (1 - lam) * c0 w) * K m w := by funext m; ring
      rw [e1, Gam_smul _ _ (add_nonneg (mul_nonneg h0 (hc1 w)) (mul_nonneg (by linarith) (hc0 w))),
        Gam_smul _ _ (hc1 w), Gam_smul _ _ (hc0 w)]
      ring
  -- entropy is concave
  have hent : lam * ent q1 M + (1 - lam) * ent q0 M ≤ ent (fun ω => lam * q1 ω + (1 - lam) * q0 ω) M := by
    have hs : ∀ (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → ∑ ω, q ω = 1 → ent q M = Gam (law q M) := by
      intro q hq hqs
      have htot : ∑ m, law q M m = 1 := by
        unfold law
        rw [Finset.sum_comm, ← hqs]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Finset.sum_ite_eq]
        simp
      rw [Gam_eq_ent _ (fun m => law_nonneg q hq M m), htot, one_mul]
      unfold ent
      congr 1
      funext m
      rw [div_one]
    have hmixs : ∑ ω, (lam * q1 ω + (1 - lam) * q0 ω) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1s, hq0s]; ring
    rw [hs q1 hq1 hq1s, hs q0 hq0 hq0s, hs _ hmix0 hmixs]
    have e : law (fun ω => lam * q1 ω + (1 - lam) * q0 ω) M =
        fun m => lam * law q1 M m + (1 - lam) * law q0 M m := by
      funext m; exact law_mix lam q1 q0 M m
    rw [e, ← Gam_smul _ lam h0, ← Gam_smul _ (1 - lam) (by linarith)]
    exact Gam_add _ _ (fun m => mul_nonneg h0 (law_nonneg _ hq1 _ _))
      (fun m => mul_nonneg (by linarith) (law_nonneg _ hq0 _ _))
  rw [hce]
  linarith



end ConvexG

section ICConvex

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k d d' : ℕ}

lemma mix_apply (lam : ℝ) (P' P'' : Behavior IA IB OA OB) (a b x y) :
    (lam • P' + (1 - lam) • P'') a b x y = lam * P' a b x y + (1 - lam) * P'' a b x y := by
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma margA_mix (lam : ℝ) (P' P'' : Behavior IA IB OA OB) (a x) :
    margA (lam • P' + (1 - lam) • P'') a x = lam * margA P' a x + (1 - lam) * margA P'' a x := by
  unfold margA
  simp only [mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma genLaw_mix (P1 P0 : Behavior IA IB OA OB) (lam : ℝ) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k 1 d d' IA IB OA OB) (s : Fin n) (ω : GenΩ π) :
    genLaw (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) pR π s ω =
      lam * genLaw (fun _ : Fin 1 => P1) pR π s ω + (1 - lam) * genLaw (fun _ : Fin 1 => P0) pR π s ω := by
  unfold genLaw
  simp only [Fin.prod_univ_one, mix_apply]
  ring

lemma genAlice_mix (P1 P0 : Behavior IA IB OA OB) (lam : ℝ) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k 1 d d' IA IB OA OB) (ω) :
    genAliceLaw (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) pR π ω =
      lam * genAliceLaw (fun _ : Fin 1 => P1) pR π ω + (1 - lam) * genAliceLaw (fun _ : Fin 1 => P0) pR π ω := by
  unfold genAliceLaw
  simp only [Fin.prod_univ_one, margA_mix]
  ring

lemma lawR_gen (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : (Fin n → Fin k) → ℝ)
    (hpR : IsProbVec pR) (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) (s : Fin n) :
    law (genLaw (fun _ : Fin 1 => P) pR π s) (fun ω => ω.2.2.1) = pR := by
  classical
  have h1 : law (genLaw (fun _ : Fin 1 => P) pR π s) (fun ω => ω.2.2.1) =
      law (gLaw P (fun t => π.wA t.1 * pR t.2) (G1 π) s) (fun t => t.1.2) :=
    law_transport (e1 π) _ _ (genLaw_e1 P pR π s) _ _ (fun ω => rfl)
  rw [h1]
  funext r
  have h2 := law_comp (gLaw P (fun t => π.wA t.1 * pR t.2) (G1 π) s) (fun t => t.1) (fun u => u.2) r
  rw [h2, lawR_single P hNS _ (G1 π) (G1_valid π hπ) s, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single r]
  · simp only [if_true]
    rw [← Finset.sum_mul, hπ.1.2, one_mul]
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg hr]
  · simp

lemma genAlice_nonneg (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : (Fin n → Fin k) → ℝ)
    (hpR : IsProbVec pR) (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) (ω) :
    0 ≤ genAliceLaw (fun _ : Fin 1 => P) pR π ω := by
  unfold genAliceLaw
  exact mul_nonneg (mul_nonneg (mul_nonneg (hπ.1.1 _) (hpR.1 _)) (hπ.2.2.2.2.1 _ _))
    (Finset.prod_nonneg (fun l _ => margA_nonneg P hNS _ _))

lemma genLaw_nonneg (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : (Fin n → Fin k) → ℝ)
    (hpR : IsProbVec pR) (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) (s : Fin n) (ω) :
    0 ≤ genLaw (fun _ : Fin 1 => P) pR π s ω := by
  unfold genLaw
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hπ.1.1 _) (hπ.2.1.1 _)) (hpR.1 _)) (hπ.2.2.2.2.1 _ _))
    (Finset.prod_nonneg (fun l _ => hNS.1 _ _ _ _))

lemma genAlice_total (P : Behavior IA IB OA OB) (hNS : IsNonSignaling P) (pR : (Fin n → Fin k) → ℝ)
    (hpR : IsProbVec pR) (π : Protocol n k 1 d d' IA IB OA OB) (hπ : π.IsValid) :
    ∑ ω, genAliceLaw (fun _ : Fin 1 => P) pR π ω = 1 := by
  have h := (Equiv.sum_comp (e2 π) (Qa P pR π)).symm
  have hQ : ∀ ω, Qa P pR π (e2 π ω) = genAliceLaw (fun _ : Fin 1 => P) pR π ω := by
    intro ω
    obtain ⟨i, r, a, m⟩ := ω
    simp only [e2, Equiv.coe_fn_mk, genAliceLaw, Qa, fin1_eta, Fin.prod_univ_one, inputOf_one]
    ring
  simp only [hQ] at h
  rw [← h]
  unfold Qa
  obtain ⟨hwA, hwB, -, -, hch0, hch1⟩ := hπ
  rw [Fintype.sum_prod_type]
  have : ∀ t : Fin π.KA × (Fin n → Fin k), ∑ v : OA × Fin d', π.wA t.1 * pR t.2 *
      margA P v.1 ((π.alice t.1 t.2 []).2) *
      π.chan (π.enc t.2 (π.recX t.1 t.2 (fun _ => v.1)) (fun _ => v.1)) v.2 = π.wA t.1 * pR t.2 := by
    intro t
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hch1, mul_one]
    rw [margA_rows P hNS, mul_one]
  simp only [this]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hpR.2, mul_one]
  exact hwA.2

lemma lawMW_gen (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k 1 d d' IA IB OA OB) (m' : Fin d')
    (w : (Fin n → Fin k) × (Fin 1 → Fin 1 × IA) × (Fin 1 → OA)) :
    law (genAliceLaw (fun _ : Fin 1 => P) pR π)
        (fun ω => (ω.2.2.2, (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1))) (m', w) =
      (∑ i, if π.recX i w.1 w.2.2 = w.2.1 then
        π.wA i * pR w.1 * ∏ l, margA P (w.2.2 l) (Strategy.inputOf (π.alice i w.1) w.2.2 l) else 0) *
        π.chan (π.enc w.1 w.2.1 w.2.2) m' := by
  classical
  obtain ⟨r, x, a⟩ := w
  unfold law genAliceLaw
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (r, a, m')]
  · by_cases hx : π.recX i r a = x
    · simp only [hx, if_true]
      ring
    · have : ¬ ((m', (r, π.recX i r a, a)) = (m', (r, x, a))) := by
        intro h; apply hx; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
      simp only [hx, if_false, zero_mul]
      rw [if_neg this]
  · intro t _ ht
    rw [if_neg]
    intro h
    apply ht
    obtain ⟨r', a', m''⟩ := t
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [h1, h2, h4]
  · simp

theorem ic_convex (P1 P0 : Behavior IA IB OA OB) (hN1 : IsNonSignaling P1) (hN0 : IsNonSignaling P0)
    (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (n : ℕ)
    (H1 : SatisfiesIC n (fun _ : Fin 1 => P1)) (H0 : SatisfiesIC n (fun _ : Fin 1 => P0)) :
    SatisfiesIC n (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) := by
  classical
  intro k d d' pR π hpR hπ
  have h1 := H1 k d d' pR π hpR hπ
  have h0 := H0 k d d' pR π hpR hπ
  unfold genLHS genRHS at h1 h0 ⊢
  have hL : ∀ s, cmi (genLaw (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) pR π s) (fun ω => ω.2.2.1 s)
      (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun ω => prefixOf ω.2.2.1 s) ≤
      lam * cmi (genLaw (fun _ : Fin 1 => P1) pR π s) (fun ω => ω.2.2.1 s)
        (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun ω => prefixOf ω.2.2.1 s) +
      (1 - lam) * cmi (genLaw (fun _ : Fin 1 => P0) pR π s) (fun ω => ω.2.2.1 s)
        (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun ω => prefixOf ω.2.2.1 s) := by
    intro s
    have e : genLaw (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) pR π s =
        fun ω => lam * genLaw (fun _ : Fin 1 => P1) pR π s ω + (1 - lam) * genLaw (fun _ : Fin 1 => P0) pR π s ω := by
      funext ω; exact genLaw_mix P1 P0 lam pR π s ω
    rw [e]
    apply cmi_convex lam hl0 hl1 _ _ (genLaw_nonneg P1 hN1 pR hpR π hπ s) (genLaw_nonneg P0 hN0 pR hpR π hπ s)
    funext z
    have ha := law_comp (genLaw (fun _ : Fin 1 => P1) pR π s) (fun ω => ω.2.2.1) (fun r => (r s, prefixOf r s)) z
    have hb := law_comp (genLaw (fun _ : Fin 1 => P0) pR π s) (fun ω => ω.2.2.1) (fun r => (r s, prefixOf r s)) z
    rw [ha, hb, lawR_gen P1 hN1 pR hpR π hπ s, lawR_gen P0 hN0 pR hpR π hπ s]
  have hR : lam * mi (genAliceLaw (fun _ : Fin 1 => P1) pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1))
        (fun ω => ω.2.2.2) +
      (1 - lam) * mi (genAliceLaw (fun _ : Fin 1 => P0) pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1))
        (fun ω => ω.2.2.2) ≤
      mi (genAliceLaw (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) pR π)
        (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1)) (fun ω => ω.2.2.2) := by
    have e : genAliceLaw (fun _ : Fin 1 => lam • P1 + (1 - lam) • P0) pR π =
        fun ω => lam * genAliceLaw (fun _ : Fin 1 => P1) pR π ω + (1 - lam) * genAliceLaw (fun _ : Fin 1 => P0) pR π ω := by
      funext ω; exact genAlice_mix P1 P0 lam pR π ω
    rw [e]
    exact mi_concave lam hl0 hl1 _ _ (genAlice_nonneg P1 hN1 pR hpR π hπ) (genAlice_nonneg P0 hN0 pR hpR π hπ)
      (genAlice_total P1 hN1 pR hpR π hπ) (genAlice_total P0 hN0 pR hpR π hπ) _ _
      (fun w => ∑ i, if π.recX i w.1 w.2.2 = w.2.1 then
        π.wA i * pR w.1 * ∏ l, margA P1 (w.2.2 l) (Strategy.inputOf (π.alice i w.1) w.2.2 l) else 0)
      (fun w => ∑ i, if π.recX i w.1 w.2.2 = w.2.1 then
        π.wA i * pR w.1 * ∏ l, margA P0 (w.2.2 l) (Strategy.inputOf (π.alice i w.1) w.2.2 l) else 0)
      (fun w => Finset.sum_nonneg (fun i _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hπ.1.1 _) (hpR.1 _)) (Finset.prod_nonneg (fun l _ => margA_nonneg P1 hN1 _ _))
        · exact le_rfl))
      (fun w => Finset.sum_nonneg (fun i _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hπ.1.1 _) (hpR.1 _)) (Finset.prod_nonneg (fun l _ => margA_nonneg P0 hN0 _ _))
        · exact le_rfl))
      (fun m' w => π.chan (π.enc w.1 w.2.1 w.2.2) m')
      (fun m' w => by convert lawMW_gen P1 pR π m' w) (fun m' w => by convert lawMW_gen P0 pR π m' w)
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hL s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h1' : 0 ≤ 1 - lam := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hl0, mul_le_mul_of_nonneg_left h0 h1']

end ICConvex

section Cor2

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

lemma NS_mix (P1 P0 : Behavior IA IB OA OB) (h1 : IsNonSignaling P1) (h0 : IsNonSignaling P0)
    (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) : IsNonSignaling (lam • P1 + (1 - lam) • P0) := by
  have hl1' : 0 ≤ 1 - lam := by linarith
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · rw [mix_apply]
    exact add_nonneg (mul_nonneg hl0 (h1.1 _ _ _ _)) (mul_nonneg hl1' (h0.1 _ _ _ _))
  · simp only [mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2.1 x y, h0.2.1 x y]
    ring
  · simp only [mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2.2.1 b x x' y, h0.2.2.1 b x x' y]
  · simp only [mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h1.2.2.2 a x y y', h0.2.2.2 a x y y']

/-- The set of non-signalling behaviours satisfying single-copy IC for every database length. -/
def Tset : Set (Behavior IA IB OA OB) :=
  {P | IsNonSignaling P ∧ ∀ n, SatisfiesIC n (fun _ : Fin 1 => P)}

lemma Tset_convex : Convex ℝ (Tset : Set (Behavior IA IB OA OB)) := by
  intro P1 hP1 P0 hP0 a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  exact ⟨NS_mix P1 P0 hP1.1 hP0.1 a ha (by linarith),
    fun n => ic_convex P1 P0 hP1.1 hP0.1 a ha (by linarith) n (hP1.2 n) (hP0.2 n)⟩

lemma local_sub_T : (LocalSet : Set (Behavior IA IB OA OB)) ⊆ Tset := by
  unfold LocalSet
  apply convexHull_min _ Tset_convex
  rintro _ ⟨⟨al, be⟩, rfl⟩
  exact ⟨det_NS al be, fun n => cor1_det al be n⟩

end Cor2

theorem cor2 : (∀ P ∈ S32, ∀ n : ℕ, SatisfiesIC n (fun _ : Fin 1 => P)) ∧ Pstar ∉ QuantumCommuting := by
  have hb : (1 : ℝ) / 5 ≤ 21 - 12 * Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hc : ContractionCriterion Pstar := proposition_3.2 (1 / 5) (by norm_num) hb
  have hPT : Pstar ∈ (Tset : Set (Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))) :=
    ⟨hc.1, fun n => cor1 Pstar hc n⟩
  have hS : S32 ⊆ (Tset : Set (Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))) := by
    unfold S32
    exact convexHull_min (Set.union_subset local_sub_T (Set.singleton_subset_iff.mpr hPT)) Tset_convex
  exact ⟨fun P hP n => (hS hP).2 n, proposition_3.1 (1 / 5) (by norm_num) (by norm_num)⟩

end T2

theorem solution :
    (∀ P ∈ S32, ∀ n : ℕ, SatisfiesIC n (fun _ : Fin 1 => P)) ∧ Pstar ∉ QuantumCommuting :=
  T2.cor2
