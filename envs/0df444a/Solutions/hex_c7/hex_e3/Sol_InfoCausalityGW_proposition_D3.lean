-- Prove2me | solution 1 for InfoCausalityGW.proposition_D3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:58:21.423907+00:00
-- url     : https://prove2.me/submissions/04d30d5b-cd77-4144-99a0-867551f5e6b8

import Mathlib
import Definitions.hex_4e.hex_93.Def_InfoCausalityGW_Contraction
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples
import Theorems.hex_62.hex_6d.Thm_InfoCausalityGW_proposition_3
import Definitions.hex_52.hex_2b.Def_InfoCausalityGW_Ired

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

end T2

namespace W58
open T2

/-! ## Part 1: generic lemmas -/

noncomputable def phi (x : ℝ) : ℝ := -(x * Real.logb 2 x)

lemma phi_zero : phi 0 = 0 := by simp [phi]

lemma entropy_eq_phi {α : Type} [Fintype α] (q : α → ℝ) :
    FuchsVdGraaf.entropy q = ∑ a, phi (q a) := by
  unfold FuchsVdGraaf.entropy phi
  rw [Finset.sum_neg_distrib]

lemma sum_phi_eq {X : Type} [Fintype X] (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    ∑ x, phi (u x) = phi (∑ x, u x) + Gam u := by
  rw [Gam_alt u hu]
  unfold phi
  rw [Finset.sum_neg_distrib]
  ring

lemma phi_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : phi (a * b) = b * phi a + a * phi b := by
  unfold phi
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp
  rcases hb.eq_or_lt with h' | h'
  · rw [← h']; simp
  rw [Real.logb_mul h.ne' h'.ne']; ring

lemma Gam_smul_prob {X : Type} [Fintype X] (π : X → ℝ) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (c : ℝ) (hc : 0 ≤ c) : Gam (fun x => c * π x) = c * FuchsVdGraaf.entropy π := by
  rw [Gam_smul π c hc, Gam_eq_ent π hπ0, hπ1]
  simp

lemma Gam_zero {X : Type} [Fintype X] : Gam (fun _ : X => (0 : ℝ)) = 0 := by
  unfold Gam; simp

lemma sum_phi_smul_prob {X : Type} [Fintype X] (π : X → ℝ) (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) (c : ℝ) (hc : 0 ≤ c) :
    ∑ x, phi (c * π x) = phi c + c * FuchsVdGraaf.entropy π := by
  rw [entropy_eq_phi, Finset.mul_sum]
  rw [show phi c = ∑ x, π x * phi c by rw [← Finset.sum_mul, hπ1, one_mul]]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => phi_mul c (π x) hc (hπ0 x))

section Prod

variable {Y B : Type} [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]

lemma sum_prod_pi (f : Y → B → ℝ) :
    ∑ ξ : Y → B, ∏ y, f y (ξ y) = ∏ y, ∑ b, f y b :=
  (Fintype.prod_sum f).symm

lemma sum_prod_pi_mul (f : Y → B → ℝ) (y0 : Y) (g : B → ℝ) :
    ∑ ξ : Y → B, (∏ y, f y (ξ y)) * g (ξ y0) =
      (∑ b, f y0 b * g b) * ∏ y ∈ Finset.univ.erase y0, ∑ b, f y b := by
  set f' : Y → B → ℝ := fun y b => if y = y0 then f y b * g b else f y b with hf'
  have h1 : ∀ ξ : Y → B, (∏ y, f y (ξ y)) * g (ξ y0) = ∏ y, f' y (ξ y) := by
    intro ξ
    rw [← Finset.mul_prod_erase Finset.univ (fun y => f' y (ξ y)) (Finset.mem_univ y0),
      ← Finset.mul_prod_erase Finset.univ (fun y => f y (ξ y)) (Finset.mem_univ y0)]
    have h2 : ∏ y ∈ Finset.univ.erase y0, f' y (ξ y) = ∏ y ∈ Finset.univ.erase y0, f y (ξ y) := by
      apply Finset.prod_congr rfl
      intro y hy
      simp [hf', Finset.ne_of_mem_erase hy]
    rw [h2]; simp only [hf', if_true]; ring
  rw [Finset.sum_congr rfl (fun ξ _ => h1 ξ), sum_prod_pi f',
    ← Finset.mul_prod_erase Finset.univ (fun y => ∑ b, f' y b) (Finset.mem_univ y0)]
  congr 1
  · simp [hf']
  · apply Finset.prod_congr rfl
    intro y hy
    simp [hf', Finset.ne_of_mem_erase hy]

lemma sum_prod_pi_fix (f : Y → B → ℝ) (y0 : Y) (b0 : B) :
    ∑ ξ : Y → B, (if ξ y0 = b0 then ∏ y, f y (ξ y) else 0) =
      f y0 b0 * ∏ y ∈ Finset.univ.erase y0, ∑ b, f y b := by
  have := sum_prod_pi_mul f y0 (fun b => if b = b0 then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [← this]

lemma prod_logb (π : Y → B → ℝ) (ξ : Y → B) :
    (∏ y, π y (ξ y)) * Real.logb 2 (∏ y, π y (ξ y)) =
      (∏ y, π y (ξ y)) * ∑ y, Real.logb 2 (π y (ξ y)) := by
  by_cases h : ∀ y, π y (ξ y) ≠ 0
  · congr 1
    unfold Real.logb
    rw [Real.log_prod (fun y _ => h y), Finset.sum_div]
  · push_neg at h
    obtain ⟨y, hy⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ y) hy]
    simp

lemma sum_phi_prod (π : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ π y b) (h1 : ∀ y, ∑ b, π y b = 1) :
    ∑ ξ : Y → B, phi (∏ y, π y (ξ y)) = ∑ y, FuchsVdGraaf.entropy (π y) := by
  have key : ∀ y, ∑ ξ : Y → B, (∏ y', π y' (ξ y')) * Real.logb 2 (π y (ξ y)) =
      ∑ b, π y b * Real.logb 2 (π y b) := by
    intro y
    rw [sum_prod_pi_mul π y (fun b => Real.logb 2 (π y b))]
    rw [Finset.prod_eq_one (fun y' _ => h1 y'), mul_one]
  unfold phi FuchsVdGraaf.entropy
  calc ∑ ξ : Y → B, -((∏ y, π y (ξ y)) * Real.logb 2 (∏ y, π y (ξ y)))
      = ∑ ξ : Y → B, -(∑ y, (∏ y', π y' (ξ y')) * Real.logb 2 (π y (ξ y))) := by
        refine Finset.sum_congr rfl (fun ξ _ => ?_)
        rw [prod_logb, Finset.mul_sum]
    _ = -∑ y, ∑ ξ : Y → B, (∏ y', π y' (ξ y')) * Real.logb 2 (π y (ξ y)) := by
        rw [Finset.sum_neg_distrib, Finset.sum_comm]
    _ = ∑ y, -∑ b, π y b * Real.logb 2 (π y b) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [key y]

lemma sum_phi_scaled_prod (c : ℝ) (hc : 0 ≤ c) (π : Y → B → ℝ) (h0 : ∀ y b, 0 ≤ π y b)
    (h1 : ∀ y, ∑ b, π y b = 1) :
    ∑ ξ : Y → B, phi (c * ∏ y, π y (ξ y)) = phi c + c * ∑ y, FuchsVdGraaf.entropy (π y) := by
  have hP0 : ∀ ξ : Y → B, 0 ≤ ∏ y, π y (ξ y) := fun ξ => Finset.prod_nonneg (fun y _ => h0 y _)
  have hP1 : ∑ ξ : Y → B, ∏ y, π y (ξ y) = 1 := by
    rw [sum_prod_pi]; simp [h1]
  rw [sum_phi_smul_prob (fun ξ : Y → B => ∏ y, π y (ξ y)) hP0 hP1 c hc, entropy_eq_phi,
    sum_phi_prod π h0 h1]

end Prod


/-! ## Part 2: the replacement step -/

abbrev Tab (c : ℕ) (IB OB : Type) := Fin c → Option (IB → OB)

lemma sum_upd {c : ℕ} {X : Type} [Fintype X] [DecidableEq X] (ℓ : Fin c) (v : Option X)
    (H : (Fin c → Option X) → ℝ) :
    ∑ Ξ : Fin c → Option X, (if Ξ ℓ = v then H (Function.update Ξ ℓ none) else 0) =
      ∑ Ξ : Fin c → Option X, (if Ξ ℓ = none then H Ξ else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun Ξ => Function.update Ξ ℓ none) (fun Ξ => Function.update Ξ ℓ v)
  · intro Ξ _; simp
  · intro Ξ _; simp
  · intro Ξ hΞ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΞ
    funext j
    by_cases hj : j = ℓ
    · subst hj; simp [hΞ]
    · simp [Function.update_of_ne hj]
  · intro Ξ hΞ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΞ
    funext j
    by_cases hj : j = ℓ
    · subst hj; simp [hΞ]
    · simp [Function.update_of_ne hj]
  · intro Ξ _; rfl

lemma phi_sum_some {X : Type} [Fintype X] [DecidableEq X] (o : Option X) (f : X → ℝ) :
    phi (∑ ξ, if o = some ξ then f ξ else 0) = ∑ ξ, if o = some ξ then phi (f ξ) else 0 := by
  cases o with
  | none => simp [phi_zero]
  | some ξ0 => simp

/-- the event that the table reproduces outcome `b j` at input `y j` on every filled box -/
def Ev {c : ℕ} {IB OB : Type} (y : Fin c → IB) (b : Fin c → OB) (Ξ : Tab c IB OB) : Prop :=
  ∀ j ξ, Ξ j = some ξ → ξ (y j) = b j

lemma Ev_upd {c : ℕ} {IB OB : Type} (y : Fin c → IB) (b : Fin c → OB) (Ξ : Tab c IB OB)
    (ℓ : Fin c) (ξ : IB → OB) (h : Ξ ℓ = some ξ) :
    Ev y b Ξ ↔ (ξ (y ℓ) = b ℓ ∧ Ev y b (Function.update Ξ ℓ none)) := by
  constructor
  · intro hE
    refine ⟨hE ℓ ξ h, ?_⟩
    intro j ξ' hj
    by_cases hjl : j = ℓ
    · subst hjl; simp at hj
    · rw [Function.update_of_ne hjl] at hj
      exact hE j ξ' hj
  · rintro ⟨h1, h2⟩ j ξ' hj
    by_cases hjl : j = ℓ
    · subst hjl
      rw [h] at hj
      cases hj
      exact h1
    · apply h2 j ξ'
      rw [Function.update_of_ne hjl]
      exact hj

lemma Ev_none {c : ℕ} {IB OB : Type} (y : Fin c → IB) (b : Fin c → OB) :
    Ev y b (fun _ => none) := by
  intro j ξ h; simp at h

section Step

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]
variable {c : ℕ} {M : Type} [Fintype M] [DecidableEq M]

lemma sumA_eq_margB (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (b : OB) (x : IA)
    (y : IB) : ∑ a, P a b x y = margB P b y := by
  unfold margB
  have : ∀ x', ∑ a, P a b x' y = ∑ a, P a b x y := fun x' => hP.2.2.1 b x' x y
  rw [Finset.sum_congr rfl (fun x' _ => this x'), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IA : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := IA)
    exact_mod_cast this.ne'
  field_simp

lemma margB_rows (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (y : IB) :
    ∑ b, margB P b y = 1 := by
  set x := Classical.arbitrary IA
  rw [← hP.2.1 x y, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => (sumA_eq_margB P hP b x y).symm)

lemma margB_nonneg (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (b : OB) (y : IB) :
    0 ≤ margB P b y := by
  rw [← sumA_eq_margB P hP b (Classical.arbitrary IA) y]
  exact Finset.sum_nonneg (fun a _ => hP.1 _ _ _ _)

lemma chanW_nonneg (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) (y : IB)
    (b : OB) (a : OA) : 0 ≤ chanW P x y b a := by
  unfold chanW
  apply div_nonneg (hP.1 _ _ _ _)
  unfold margA
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hP.1 _ _ _ _)))

lemma chanW_sum (P : Behavior IA IB OA OB) (hP : IsNonSignaling P)
    (hmarg : ∀ a x, 0 < margA P a x) (x : IA) (y : IB) (a : OA) :
    ∑ b, chanW P x y b a = 1 := by
  unfold chanW
  rw [← Finset.sum_div, sumB_eq_margA P hP a x y, div_self (hmarg a x).ne']

lemma chanW_mul (P : Behavior IA IB OA OB) (hmarg : ∀ a x, 0 < margA P a x) (x : IA) (y : IB)
    (b : OB) (a : OA) : chanW P x y b a * margA P a x = P a b x y := by
  unfold chanW
  field_simp [(hmarg a x).ne']

lemma chanW_sum' (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) (y : IB) (a : OA)
    (h : margA P a x ≠ 0) : ∑ b, chanW P x y b a = 1 := by
  unfold chanW
  rw [← Finset.sum_div, sumB_eq_margA P hP a x y, div_self h]

lemma chanW_mul' (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) (y : IB)
    (b : OB) (a : OA) : chanW P x y b a * margA P a x = P a b x y := by
  by_cases h : margA P a x = 0
  · rw [h, mul_zero]
    have h1 : ∑ b', P a b' x y = 0 := by rw [sumB_eq_margA P hP a x y, h]
    exact ((Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hP.1 a b' x y)).mp h1 b
      (Finset.mem_univ b)).symm
  · unfold chanW
    field_simp

noncomputable def mbar {ρ : Type} (μ : (ρ × OA) × M × Tab c IB OB → ℝ) (r : ρ) (m : M)
    (Ξ : Tab c IB OB) : ℝ :=
  ∑ o, μ ((r, o), m, Ξ)

noncomputable def Vy {ρ : Type} (PP : ρ → Behavior IA IB OA OB) (x : ρ → IA) (μ : (ρ × OA) × M × Tab c IB OB → ℝ) (r : ρ)
    (m : M) (Ξ : Tab c IB OB) (y : IB) (b : OB) : ℝ :=
  ∑ o, chanW (PP r) (x r) y b o * μ ((r, o), m, Ξ)

noncomputable def nu {ρ : Type} (PP : ρ → Behavior IA IB OA OB) (x : ρ → IA) (μ : (ρ × OA) × M × Tab c IB OB → ℝ) (r : ρ)
    (m : M) (Ξ : Tab c IB OB) (ξ : IB → OB) : ℝ :=
  mbar μ r m Ξ * ∏ y, (Vy PP x μ r m Ξ y (ξ y) / mbar μ r m Ξ)

noncomputable def stepQ {ρ : Type} (PP : ρ → Behavior IA IB OA OB) (ℓ : ρ → Fin c) (x : ρ → IA)
    (μ : (ρ × OA) × M × Tab c IB OB → ℝ) : ρ × M × Tab c IB OB → ℝ :=
  fun ω => ∑ ξ : IB → OB, if ω.2.2 (ℓ ω.1) = some ξ then
    nu PP x μ ω.1 ω.2.1 (Function.update ω.2.2 (ℓ ω.1) none) ξ else 0

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (PP : ρ → Behavior IA IB OA OB)
  (hNS : ∀ r, IsNonSignaling (PP r)) (x : ρ → IA) (ℓ : ρ → Fin c)
  (μ : (ρ × OA) × M × Tab c IB OB → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω)
  (hz : ∀ r o m Ξ, margA (PP r) o (x r) = 0 → μ ((r, o), m, Ξ) = 0)
include hμ0

lemma mbar_nonneg (r : ρ) (m : M) (Ξ : Tab c IB OB) : 0 ≤ mbar μ r m Ξ :=
  Finset.sum_nonneg (fun o _ => hμ0 _)

lemma mu_zero_of_mbar (r : ρ) (m : M) (Ξ : Tab c IB OB) (h : mbar μ r m Ξ = 0) (o : OA) :
    μ ((r, o), m, Ξ) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hμ0 ((r, o), m, Ξ))).mp h o (Finset.mem_univ o)

include hNS in
lemma Vy_nonneg (r : ρ) (m : M) (Ξ : Tab c IB OB) (y : IB) (b : OB) : 0 ≤ Vy PP x μ r m Ξ y b :=
  Finset.sum_nonneg (fun o _ => mul_nonneg (chanW_nonneg (PP r) (hNS r) _ _ _ _) (hμ0 _))

lemma Vy_zero (r : ρ) (m : M) (Ξ : Tab c IB OB) (h : mbar μ r m Ξ = 0) (y : IB) (b : OB) :
    Vy PP x μ r m Ξ y b = 0 := by
  unfold Vy
  simp [mu_zero_of_mbar μ hμ0 r m Ξ h]

include hNS hz in
lemma Vy_sum (r : ρ) (m : M) (Ξ : Tab c IB OB) (y : IB) :
    ∑ b, Vy PP x μ r m Ξ y b = mbar μ r m Ξ := by
  unfold Vy mbar
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  by_cases h0 : margA (PP r) o (x r) = 0
  · rw [hz r o m Ξ h0]; simp
  · rw [← Finset.sum_mul, chanW_sum' (PP r) (hNS r) (x r) y o h0, one_mul]

include hNS hz in
lemma nu_sum (r : ρ) (m : M) (Ξ : Tab c IB OB) :
    ∑ ξ, nu PP x μ r m Ξ ξ = mbar μ r m Ξ := by
  unfold nu
  have hsp := sum_prod_pi (fun y b => Vy PP x μ r m Ξ y b / mbar μ r m Ξ)
  rw [← Finset.mul_sum, hsp]
  by_cases hm : mbar μ r m Ξ = 0
  · rw [hm, zero_mul]
  · have : ∀ y, ∑ b, Vy PP x μ r m Ξ y b / mbar μ r m Ξ = 1 := by
      intro y
      rw [← Finset.sum_div, Vy_sum PP hNS x μ hμ0 hz, div_self hm]
    simp [this]

include hNS hz in
lemma nu_fix (r : ρ) (m : M) (Ξ : Tab c IB OB) (y0 : IB) (b0 : OB) :
    ∑ ξ : IB → OB, (if ξ y0 = b0 then nu PP x μ r m Ξ ξ else 0) = Vy PP x μ r m Ξ y0 b0 := by
  unfold nu
  have hsp := sum_prod_pi_fix (fun y b => Vy PP x μ r m Ξ y b / mbar μ r m Ξ) y0 b0
  simp only [← mul_ite_zero]
  rw [← Finset.mul_sum, hsp]
  by_cases hm : mbar μ r m Ξ = 0
  · rw [hm, zero_mul, Vy_zero PP x μ hμ0 r m Ξ hm]
  · have : ∀ y, ∑ b, Vy PP x μ r m Ξ y b / mbar μ r m Ξ = 1 := by
      intro y
      rw [← Finset.sum_div, Vy_sum PP hNS x μ hμ0 hz, div_self hm]
    simp only [this, Finset.prod_const_one, mul_one]
    field_simp

include hNS hz in
lemma nu_phi (r : ρ) (m : M) (Ξ : Tab c IB OB) :
    ∑ ξ, phi (nu PP x μ r m Ξ ξ) = phi (mbar μ r m Ξ) + ∑ y, Gam (fun b => Vy PP x μ r m Ξ y b) := by
  by_cases hm : mbar μ r m Ξ = 0
  · have hV : ∀ y b, Vy PP x μ r m Ξ y b = 0 := fun y b => Vy_zero PP x μ hμ0 r m Ξ hm y b
    unfold nu
    simp [hm, hV, phi_zero, Gam_zero]
  · have hpos : 0 < mbar μ r m Ξ := lt_of_le_of_ne (mbar_nonneg μ hμ0 r m Ξ) (Ne.symm hm)
    set π : IB → OB → ℝ := fun y b => Vy PP x μ r m Ξ y b / mbar μ r m Ξ with hπ
    have hπ0 : ∀ y b, 0 ≤ π y b := fun y b =>
      div_nonneg (Vy_nonneg PP hNS x μ hμ0 r m Ξ y b) hpos.le
    have hπ1 : ∀ y, ∑ b, π y b = 1 := by
      intro y
      rw [hπ]; simp only
      rw [← Finset.sum_div, Vy_sum PP hNS x μ hμ0 hz, div_self hm]
    have h := sum_phi_scaled_prod (mbar μ r m Ξ) hpos.le π hπ0 hπ1
    unfold nu
    rw [h, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have : (fun b => Vy PP x μ r m Ξ y b) = fun b => mbar μ r m Ξ * π y b := by
      funext b; rw [hπ]; field_simp
    rw [this, Gam_smul_prob (π y) (hπ0 y) (hπ1 y) _ hpos.le]

end Step


section StepProps

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]
variable {c : ℕ} {M : Type} [Fintype M] [DecidableEq M]
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (PP : ρ → Behavior IA IB OA OB)
  (hNS : ∀ r, IsNonSignaling (PP r)) (x : ρ → IA) (ℓ : ρ → Fin c)
  (μ : (ρ × OA) × M × Tab c IB OB → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω)
  (hz : ∀ r o m Ξ, margA (PP r) o (x r) = 0 → μ ((r, o), m, Ξ) = 0)
  (hsupp : ∀ r o m Ξ, μ ((r, o), m, Ξ) ≠ 0 → Ξ (ℓ r) = none)

include hNS hμ0 in
lemma nu_nonneg (r : ρ) (m : M) (Ξ : Tab c IB OB) (ξ : IB → OB) : 0 ≤ nu PP x μ r m Ξ ξ :=
  mul_nonneg (mbar_nonneg μ hμ0 r m Ξ) (Finset.prod_nonneg (fun y _ =>
    div_nonneg (Vy_nonneg PP hNS x μ hμ0 r m Ξ y _) (mbar_nonneg μ hμ0 r m Ξ)))

include hNS hμ0 in
lemma stepQ_nonneg (ω : ρ × M × Tab c IB OB) : 0 ≤ stepQ PP ℓ x μ ω := by
  unfold stepQ
  refine Finset.sum_nonneg (fun ξ _ => ?_)
  split_ifs
  · exact nu_nonneg PP hNS x μ hμ0 _ _ _ _
  · exact le_refl 0

include hsupp in
lemma mbar_supp (r : ρ) (m : M) (Ξ : Tab c IB OB) (h : Ξ (ℓ r) ≠ none) : mbar μ r m Ξ = 0 :=
  Finset.sum_eq_zero (fun o _ => by
    by_contra hne
    exact h (hsupp r o m Ξ hne))

lemma sum_step_gen (r : ρ) (G : Tab c IB OB → (IB → OB) → ℝ) :
    ∑ Ξ : Tab c IB OB, ∑ ξ : IB → OB,
      (if Ξ (ℓ r) = some ξ then G (Function.update Ξ (ℓ r) none) ξ else 0) =
    ∑ Ξ : Tab c IB OB, (if Ξ (ℓ r) = none then ∑ ξ, G Ξ ξ else 0) := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun ξ _ => sum_upd (ℓ r) (some ξ) (fun Ξ => G Ξ ξ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Ξ _ => ?_)
  split_ifs <;> simp

include hNS hz hμ0 hsupp in
lemma stepQ_sum (r : ρ) (m : M) :
    ∑ Ξ, stepQ PP ℓ x μ (r, m, Ξ) = ∑ o, ∑ Ξ, μ ((r, o), m, Ξ) := by
  unfold stepQ
  simp only
  rw [sum_step_gen ℓ r (fun Ξ ξ => nu PP x μ r m Ξ ξ)]
  have : ∀ Ξ : Tab c IB OB, (if Ξ (ℓ r) = none then ∑ ξ, nu PP x μ r m Ξ ξ else 0) = mbar μ r m Ξ := by
    intro Ξ
    split_ifs with h
    · exact nu_sum PP hNS x μ hμ0 hz r m Ξ
    · exact (mbar_supp ℓ μ hsupp r m Ξ h).symm
  rw [Finset.sum_congr rfl (fun Ξ _ => this Ξ)]
  unfold mbar
  rw [Finset.sum_comm]

include hNS hz hμ0 hsupp in
lemma stepQ_phi (r : ρ) (m : M) :
    ∑ Ξ, phi (stepQ PP ℓ x μ (r, m, Ξ)) =
      ∑ Ξ, (phi (mbar μ r m Ξ) + ∑ y, Gam (fun b => Vy PP x μ r m Ξ y b)) := by
  unfold stepQ
  simp only
  simp only [phi_sum_some]
  rw [sum_step_gen ℓ r (fun Ξ ξ => phi (nu PP x μ r m Ξ ξ))]
  refine Finset.sum_congr rfl (fun Ξ _ => ?_)
  split_ifs with h
  · exact nu_phi PP hNS x μ hμ0 hz r m Ξ
  · have hm := mbar_supp ℓ μ hsupp r m Ξ h
    have hV : ∀ y b, Vy PP x μ r m Ξ y b = 0 := fun y b => Vy_zero PP x μ hμ0 r m Ξ hm y b
    simp [hm, hV, phi_zero, Gam_zero]

include hNS hz hμ0 hsupp in
lemma stepQ_ev (r : ρ) (m : M) (y : Fin c → IB) (b : Fin c → OB) :
    ∑ Ξ, (if Ev y b Ξ then stepQ PP ℓ x μ (r, m, Ξ) else 0) =
      ∑ o, chanW (PP r) (x r) (y (ℓ r)) (b (ℓ r)) o *
        ∑ Ξ, (if Ev y b Ξ then μ ((r, o), m, Ξ) else 0) := by
  unfold stepQ
  simp only
  set G : Tab c IB OB → (IB → OB) → ℝ := fun Ξ' ξ' =>
    if ξ' (y (ℓ r)) = b (ℓ r) ∧ Ev y b Ξ' then nu PP x μ r m Ξ' ξ' else 0 with hG
  have h1 : ∀ Ξ : Tab c IB OB, (if Ev y b Ξ then ∑ ξ : IB → OB, (if Ξ (ℓ r) = some ξ then
      nu PP x μ r m (Function.update Ξ (ℓ r) none) ξ else 0) else 0) =
      ∑ ξ : IB → OB, (if Ξ (ℓ r) = some ξ then G (Function.update Ξ (ℓ r) none) ξ else 0) := by
    intro Ξ
    by_cases hE : Ev y b Ξ
    · rw [if_pos hE]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      by_cases h2 : Ξ (ℓ r) = some ξ
      · rw [if_pos h2, if_pos h2, hG]
        simp only
        rw [if_pos ((Ev_upd y b Ξ (ℓ r) ξ h2).mp hE)]
      · rw [if_neg h2, if_neg h2]
    · rw [if_neg hE]
      symm
      refine Finset.sum_eq_zero (fun ξ _ => ?_)
      by_cases h2 : Ξ (ℓ r) = some ξ
      · rw [if_pos h2, hG]
        simp only
        rw [if_neg (fun h3 => hE ((Ev_upd y b Ξ (ℓ r) ξ h2).mpr h3))]
      · rw [if_neg h2]
  rw [Finset.sum_congr rfl (fun Ξ _ => h1 Ξ), sum_step_gen ℓ r G]
  have h2 : ∀ Ξ : Tab c IB OB, (if Ξ (ℓ r) = none then ∑ ξ : IB → OB, G Ξ ξ else 0) =
      if Ev y b Ξ then Vy PP x μ r m Ξ (y (ℓ r)) (b (ℓ r)) else 0 := by
    intro Ξ
    rw [hG]
    simp only
    by_cases hE : Ev y b Ξ
    · rw [if_pos hE]
      simp only [hE, and_true]
      split_ifs with h
      · exact nu_fix PP hNS x μ hμ0 hz r m Ξ _ _
      · exact (Vy_zero PP x μ hμ0 r m Ξ (mbar_supp ℓ μ hsupp r m Ξ h) _ _).symm
    · rw [if_neg hE]
      simp [hE]
  rw [Finset.sum_congr rfl (fun Ξ _ => h2 Ξ)]
  unfold Vy
  have h3 : ∀ Ξ : Tab c IB OB, (if Ev y b Ξ then ∑ o, chanW (PP r) (x r) (y (ℓ r)) (b (ℓ r)) o *
      μ ((r, o), m, Ξ) else 0) = ∑ o, chanW (PP r) (x r) (y (ℓ r)) (b (ℓ r)) o *
      (if Ev y b Ξ then μ ((r, o), m, Ξ) else 0) := by
    intro Ξ
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun Ξ _ => h3 Ξ), Finset.sum_comm]
  simp only [Finset.mul_sum]

include hμ0 in
lemma stepQ_supp (r : ρ) (m : M) (Ξ : Tab c IB OB) (h : stepQ PP ℓ x μ (r, m, Ξ) ≠ 0) :
    ∃ ξ, Ξ (ℓ r) = some ξ ∧ ∃ o, μ ((r, o), m, Function.update Ξ (ℓ r) none) ≠ 0 := by
  unfold stepQ at h
  simp only at h
  obtain ⟨ξ, _, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hξ with h1
  · refine ⟨ξ, h1, ?_⟩
    unfold nu at hξ
    have hm : mbar μ r m (Function.update Ξ (ℓ r) none) ≠ 0 := by
      intro hm; rw [hm, zero_mul] at hξ; exact hξ rfl
    obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    exact ⟨o, ho⟩
  · exact absurd rfl hξ

include hNS hz hμ0 hsupp in
lemma stepQ_sum_ev (r : ρ) (m : M) (E : Tab c IB OB → Prop) [DecidablePred E]
    (hE : ∀ Ξ v, E (Function.update Ξ (ℓ r) v) ↔ E Ξ) :
    ∑ Ξ, (if E Ξ then stepQ PP ℓ x μ (r, m, Ξ) else 0) =
      ∑ o, ∑ Ξ, (if E Ξ then μ ((r, o), m, Ξ) else 0) := by
  unfold stepQ
  simp only
  set G : Tab c IB OB → (IB → OB) → ℝ := fun Ξ' ξ' => if E Ξ' then nu PP x μ r m Ξ' ξ' else 0
    with hG
  have h1 : ∀ Ξ : Tab c IB OB, (if E Ξ then ∑ ξ : IB → OB, (if Ξ (ℓ r) = some ξ then
      nu PP x μ r m (Function.update Ξ (ℓ r) none) ξ else 0) else 0) =
      ∑ ξ : IB → OB, (if Ξ (ℓ r) = some ξ then G (Function.update Ξ (ℓ r) none) ξ else 0) := by
    intro Ξ
    have hE' : E (Function.update Ξ (ℓ r) none) ↔ E Ξ := hE Ξ none
    by_cases hEΞ : E Ξ
    · rw [if_pos hEΞ]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [hG]; simp only
      rw [if_pos (hE'.mpr hEΞ)]
    · rw [if_neg hEΞ]
      symm
      refine Finset.sum_eq_zero (fun ξ _ => ?_)
      rw [hG]; simp only
      rw [if_neg (fun h => hEΞ (hE'.mp h))]
      simp
  rw [Finset.sum_congr rfl (fun Ξ _ => h1 Ξ), sum_step_gen ℓ r G]
  have h2 : ∀ Ξ : Tab c IB OB, (if Ξ (ℓ r) = none then ∑ ξ, G Ξ ξ else 0) =
      if E Ξ then mbar μ r m Ξ else 0 := by
    intro Ξ
    rw [hG]; simp only
    by_cases hEΞ : E Ξ
    · simp only [hEΞ, if_true]
      split_ifs with h
      · exact nu_sum PP hNS x μ hμ0 hz r m Ξ
      · exact (mbar_supp ℓ μ hsupp r m Ξ h).symm
    · simp [hEΞ]
  rw [Finset.sum_congr rfl (fun Ξ _ => h2 Ξ)]
  unfold mbar
  have h3 : ∀ Ξ : Tab c IB OB, (if E Ξ then ∑ o, μ ((r, o), m, Ξ) else 0) =
      ∑ o, (if E Ξ then μ ((r, o), m, Ξ) else 0) := by
    intro Ξ; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun Ξ _ => h3 Ξ), Finset.sum_comm]

include hNS hz hμ0 hsupp in
lemma stepQ_fix (r : ρ) (m : M) (y : IB) (b : OB) :
    ∑ Ξ, (if (∃ ξ, Ξ (ℓ r) = some ξ ∧ ξ y = b) then stepQ PP ℓ x μ (r, m, Ξ) else 0) =
      ∑ Ξ, Vy PP x μ r m Ξ y b := by
  unfold stepQ
  simp only
  set G : Tab c IB OB → (IB → OB) → ℝ := fun Ξ' ξ' => if ξ' y = b then nu PP x μ r m Ξ' ξ' else 0
    with hG
  have h1 : ∀ Ξ : Tab c IB OB, (if (∃ ξ, Ξ (ℓ r) = some ξ ∧ ξ y = b) then ∑ ξ : IB → OB,
      (if Ξ (ℓ r) = some ξ then nu PP x μ r m (Function.update Ξ (ℓ r) none) ξ else 0) else 0) =
      ∑ ξ : IB → OB, (if Ξ (ℓ r) = some ξ then G (Function.update Ξ (ℓ r) none) ξ else 0) := by
    intro Ξ
    by_cases hEΞ : ∃ ξ, Ξ (ℓ r) = some ξ ∧ ξ y = b
    · rw [if_pos hEΞ]
      obtain ⟨ξ0, h0, hb⟩ := hEΞ
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      by_cases h2 : Ξ (ℓ r) = some ξ
      · rw [if_pos h2, if_pos h2, hG]; simp only
        rw [h0] at h2; cases h2
        rw [if_pos hb]
      · rw [if_neg h2, if_neg h2]
    · rw [if_neg hEΞ]
      symm
      refine Finset.sum_eq_zero (fun ξ _ => ?_)
      by_cases h2 : Ξ (ℓ r) = some ξ
      · rw [if_pos h2, hG]; simp only
        rw [if_neg (fun h3 => hEΞ ⟨ξ, h2, h3⟩)]
      · rw [if_neg h2]
  rw [Finset.sum_congr rfl (fun Ξ _ => h1 Ξ), sum_step_gen ℓ r G]
  refine Finset.sum_congr rfl (fun Ξ _ => ?_)
  rw [hG]; simp only
  split_ifs with h
  · exact nu_fix PP hNS x μ hμ0 hz r m Ξ y b
  · exact (Vy_zero PP x μ hμ0 r m Ξ (mbar_supp ℓ μ hsupp r m Ξ h) _ _).symm

end StepProps

section StepEnt

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]
variable {c : ℕ} {M : Type} [Fintype M] [DecidableEq M]
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- `h = ∑_y H(pB(·|y))` -/
noncomputable def hB (P : Behavior IA IB OA OB) : ℝ :=
  ∑ y, FuchsVdGraaf.entropy (fun b => margB P b y)

/-- Summed strong data processing (Eq. (S44) averaged): for a fixed input `x` and any joint law
`μ(z, a)` whose `a`-marginal is proportional to `pA(·|x)`,
`∑_y gap(Z, B_y) ≤ gap(Z, A)`. -/
def GapProp (P : Behavior IA IB OA OB) : Prop :=
  ∀ (x : IA) (Z : Type) [Fintype Z] (μ : Z → OA → ℝ) (c : ℝ), 0 ≤ c → (∀ z a, 0 ≤ μ z a) →
    (∀ a, ∑ z, μ z a = c * margA P a x) →
    ∑ y, gap (fun z b => ∑ a, chanW P x y b a * μ z a) ≤ gap μ

lemma margA_nonneg' (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA) :
    0 ≤ margA P a x := by
  unfold margA
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hP.1 _ _ _ _)))

lemma stepQ_entropy (PP : ρ → Behavior IA IB OA OB) (hNS : ∀ r, IsNonSignaling (PP r))
    (hG : ∀ r, GapProp (PP r)) (x : ρ → IA) (ℓ : ρ → Fin c)
    (μ : (ρ × OA) × M × Tab c IB OB → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hsupp : ∀ r o m Ξ, μ ((r, o), m, Ξ) ≠ 0 → Ξ (ℓ r) = none)
    (p : ρ → ℝ) (hp0 : ∀ r, 0 ≤ p r)
    (hmar : ∀ r a, ∑ m, ∑ Ξ, μ ((r, a), m, Ξ) = p r * margA (PP r) a (x r)) :
    FuchsVdGraaf.entropy μ +
        ∑ r, p r * (hB (PP r) - FuchsVdGraaf.entropy (fun a => margA (PP r) a (x r))) ≤
      FuchsVdGraaf.entropy (stepQ PP ℓ x μ) := by
  have hz : ∀ r o m Ξ, margA (PP r) o (x r) = 0 → μ ((r, o), m, Ξ) = 0 := by
    intro r o m Ξ h
    have h1 := hmar r o
    rw [h, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg
      (fun Ξ _ => hμ0 ((r, o), m, Ξ)))).mp h1 m (Finset.mem_univ m)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun Ξ _ => hμ0 ((r, o), m, Ξ))).mp h2 Ξ
      (Finset.mem_univ Ξ)
  have eQ : FuchsVdGraaf.entropy (stepQ PP ℓ x μ) = ∑ r, ∑ m, ∑ Ξ,
      (phi (mbar μ r m Ξ) + ∑ y, Gam (fun b => Vy PP x μ r m Ξ y b)) := by
    rw [entropy_eq_phi, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    exact stepQ_phi PP hNS x ℓ μ hμ0 hz hsupp r m
  have eμ : FuchsVdGraaf.entropy μ = ∑ r, ∑ m, ∑ Ξ,
      (phi (mbar μ r m Ξ) + Gam (fun o => μ ((r, o), m, Ξ))) := by
    rw [entropy_eq_phi, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun Ξ _ => ?_))
    rw [sum_phi_eq (fun o => μ ((r, o), m, Ξ)) (fun o => hμ0 _)]
    rfl
  have key : ∀ r, p r * (hB (PP r) - FuchsVdGraaf.entropy (fun a => margA (PP r) a (x r))) ≤
      ∑ m, ∑ Ξ, (∑ y, Gam (fun b => Vy PP x μ r m Ξ y b)) -
        ∑ m, ∑ Ξ, Gam (fun o => μ ((r, o), m, Ξ)) := by
    intro r
    have hg := hG r (x r) (M × Tab c IB OB) (fun z a => μ ((r, a), z.1, z.2)) (p r) (hp0 r)
      (fun z a => hμ0 _) (fun a => by rw [Fintype.sum_prod_type]; exact hmar r a)
    have hV' : ∀ y, (fun (z : M × Tab c IB OB) (b : OB) =>
        ∑ a, chanW (PP r) (x r) y b a * μ ((r, a), z.1, z.2)) =
        fun z b => Vy PP x μ r z.1 z.2 y b := by
      intro y; funext z b; rfl
    simp only [hV'] at hg
    have hsumV : ∀ y b, ∑ z : M × Tab c IB OB, Vy PP x μ r z.1 z.2 y b =
        p r * margB (PP r) b y := by
      intro y b
      unfold Vy
      rw [Finset.sum_comm]
      rw [show (∑ o, ∑ z : M × Tab c IB OB, chanW (PP r) (x r) y b o * μ ((r, o), z.1, z.2)) =
          ∑ o, chanW (PP r) (x r) y b o * (p r * margA (PP r) o (x r)) by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        rw [← Finset.mul_sum, Fintype.sum_prod_type, hmar r o]]
      rw [← sumA_eq_margB (PP r) (hNS r) b (x r) y, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [← chanW_mul' (PP r) (hNS r) (x r) y b o]; ring
    have hsumA : ∀ a, ∑ z : M × Tab c IB OB, μ ((r, a), z.1, z.2) =
        p r * margA (PP r) a (x r) := by
      intro a; rw [Fintype.sum_prod_type, hmar r a]
    have hgapV : ∀ y, gap (fun (z : M × Tab c IB OB) b => Vy PP x μ r z.1 z.2 y b) =
        p r * FuchsVdGraaf.entropy (fun b => margB (PP r) b y) -
          ∑ z : M × Tab c IB OB, Gam (fun b => Vy PP x μ r z.1 z.2 y b) := by
      intro y
      unfold gap
      congr 1
      rw [show (fun b => ∑ z : M × Tab c IB OB, Vy PP x μ r z.1 z.2 y b) =
        fun b => p r * margB (PP r) b y from funext (hsumV y)]
      exact Gam_smul_prob _ (fun b => margB_nonneg (PP r) (hNS r) b y)
        (margB_rows (PP r) (hNS r) y) _ (hp0 r)
    have hgapA : gap (fun (z : M × Tab c IB OB) a => μ ((r, a), z.1, z.2)) =
        p r * FuchsVdGraaf.entropy (fun a => margA (PP r) a (x r)) -
          ∑ z : M × Tab c IB OB, Gam (fun a => μ ((r, a), z.1, z.2)) := by
      unfold gap
      congr 1
      rw [show (fun a => ∑ z : M × Tab c IB OB, μ ((r, a), z.1, z.2)) =
        fun a => p r * margA (PP r) a (x r) from funext hsumA]
      exact Gam_smul_prob _ (fun a => margA_nonneg' (PP r) (hNS r) a _)
        (margA_rows (PP r) (hNS r) (x r)) _ (hp0 r)
    simp only [hgapV, hgapA] at hg
    rw [Finset.sum_sub_distrib] at hg
    have e1 : ∑ m, ∑ Ξ, (∑ y, Gam (fun b => Vy PP x μ r m Ξ y b)) =
        ∑ y, ∑ z : M × Tab c IB OB, Gam (fun b => Vy PP x μ r z.1 z.2 y b) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset IB))]
      rw [Fintype.sum_prod_type]
    have e2 : ∑ m, ∑ Ξ, Gam (fun o => μ ((r, o), m, Ξ)) =
        ∑ z : M × Tab c IB OB, Gam (fun a => μ ((r, a), z.1, z.2)) := by
      rw [Fintype.sum_prod_type]
    unfold hB
    rw [mul_sub, Finset.mul_sum, e1, e2]
    linarith
  rw [eQ, eμ]
  have h3 : ∀ r, ∑ m, ∑ Ξ, (phi (mbar μ r m Ξ) + ∑ y, Gam (fun b => Vy PP x μ r m Ξ y b)) =
      ∑ m, ∑ Ξ, (phi (mbar μ r m Ξ) + Gam (fun o => μ ((r, o), m, Ξ))) +
      (∑ m, ∑ Ξ, (∑ y, Gam (fun b => Vy PP x μ r m Ξ y b)) -
        ∑ m, ∑ Ξ, Gam (fun o => μ ((r, o), m, Ξ))) := by
    intro r
    simp only [Finset.sum_add_distrib]; ring
  rw [Finset.sum_congr rfl (fun r _ => h3 r), Finset.sum_add_distrib]
  have := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => key r)
  linarith

end StepEnt

/-! ## Part 4: chronological strategies and the recursion -/

section Chrono

variable {c : ℕ} {I O : Type}

def pref {t : ℕ} (ã : Fin t → O) (i : ℕ) : List O := (List.ofFn ã).take i

def cbox {t : ℕ} (σ : Strategy c I O) (ã : Fin t → O) (i : Fin t) : Fin c := (σ (pref ã i)).1

def cin {t : ℕ} (σ : Strategy c I O) (ã : Fin t → O) (i : Fin t) : I := (σ (pref ã i)).2

def shift (σ : Strategy c I O) (o : O) : Strategy c I O := fun h => σ (o :: h)

lemma pref_zero {t : ℕ} (ã : Fin t → O) : pref ã 0 = [] := by simp [pref]

lemma pref_cons_succ {t : ℕ} (o : O) (ã : Fin t → O) (i : ℕ) :
    pref (Fin.cons o ã : Fin (t + 1) → O) (i + 1) = o :: pref ã i := by
  unfold pref
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.take_succ_cons]

lemma cbox_cons_zero {t : ℕ} (σ : Strategy c I O) (o : O) (ã : Fin t → O) :
    cbox σ (Fin.cons o ã : Fin (t + 1) → O) 0 = (σ []).1 := by
  unfold cbox; rw [Fin.val_zero, pref_zero]

lemma cin_cons_zero {t : ℕ} (σ : Strategy c I O) (o : O) (ã : Fin t → O) :
    cin σ (Fin.cons o ã : Fin (t + 1) → O) 0 = (σ []).2 := by
  unfold cin; rw [Fin.val_zero, pref_zero]

lemma cbox_cons_succ {t : ℕ} (σ : Strategy c I O) (o : O) (ã : Fin t → O) (i : Fin t) :
    cbox σ (Fin.cons o ã : Fin (t + 1) → O) i.succ = cbox (shift σ o) ã i := by
  unfold cbox shift; rw [Fin.val_succ, pref_cons_succ]

lemma cin_cons_succ {t : ℕ} (σ : Strategy c I O) (o : O) (ã : Fin t → O) (i : Fin t) :
    cin σ (Fin.cons o ã : Fin (t + 1) → O) i.succ = cin (shift σ o) ã i := by
  unfold cin shift; rw [Fin.val_succ, pref_cons_succ]

lemma sum_cons {t : ℕ} [Fintype O] (F : (Fin (t + 1) → O) → ℝ) :
    ∑ ã, F ã = ∑ o, ∑ ã' : Fin t → O, F (Fin.cons o ã') := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => O)).sum_comp, Fintype.sum_prod_type]
  rfl

end Chrono

section Core

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]
variable {c : ℕ} {M : Type} [Fintype M] [DecidableEq M]
variable (Pb : Fin c → Behavior IA IB OA OB)

noncomputable def Aw {ρ : Type} {t : ℕ} (σ : ρ → Strategy c IA OA) (p : ρ → ℝ) (r : ρ)
    (ã : Fin t → OA) : ℝ :=
  p r * ∏ i, margA (Pb (cbox (σ r) ã i)) (ã i) (cin (σ r) ã i)

lemma Aw_cons {ρ : Type} {t : ℕ} (σ : ρ → Strategy c IA OA) (p : ρ → ℝ) (r : ρ) (o : OA)
    (ã : Fin t → OA) :
    Aw Pb σ p r (Fin.cons o ã : Fin (t + 1) → OA) =
      Aw Pb (fun ro : ρ × OA => shift (σ ro.1) ro.2)
        (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) (r, o) ã := by
  unfold Aw
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, cin_cons_zero, cin_cons_succ, cbox_cons_zero,
    cbox_cons_succ]
  ring

variable {Pb}

lemma sum_adapt (hNS : ∀ j, IsNonSignaling (Pb j)) (t : ℕ) : ∀ σ : Strategy c IA OA,
    ∑ ã : Fin t → OA, ∏ i, margA (Pb (cbox σ ã i)) (ã i) (cin σ ã i) = 1 := by
  induction t with
  | zero => intro σ; simp
  | succ t ih =>
    intro σ
    rw [sum_cons]
    have : ∀ o, ∑ ã' : Fin t → OA, ∏ i, margA (Pb (cbox σ (Fin.cons o ã' : Fin (t + 1) → OA) i))
        ((Fin.cons o ã' : Fin (t + 1) → OA) i)
        (cin σ (Fin.cons o ã' : Fin (t + 1) → OA) i) = margA (Pb (σ []).1) o ((σ []).2) := by
      intro o
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cin_cons_zero, cin_cons_succ,
        cbox_cons_zero, cbox_cons_succ]
      rw [← Finset.mul_sum, ih (shift σ o), mul_one]
    rw [Finset.sum_congr rfl (fun o _ => this o)]
    exact margA_rows _ (hNS _) _

lemma sum_Aw (hNS : ∀ j, IsNonSignaling (Pb j)) {ρ : Type} {t : ℕ} (σ : ρ → Strategy c IA OA)
    (p : ρ → ℝ) (r : ρ) : ∑ ã : Fin t → OA, Aw Pb σ p r ã = p r := by
  unfold Aw
  rw [← Finset.mul_sum, sum_adapt hNS t (σ r), mul_one]

lemma Aw_nonneg (hNS : ∀ j, IsNonSignaling (Pb j)) {ρ : Type} {t : ℕ}
    (σ : ρ → Strategy c IA OA) (p : ρ → ℝ) (hp : ∀ r, 0 ≤ p r) (r : ρ) (ã : Fin t → OA) :
    0 ≤ Aw Pb σ p r ã :=
  mul_nonneg (hp r) (Finset.prod_nonneg (fun i _ => margA_nonneg' _ (hNS _) _ _))

variable (Pb) in
/-- The invariant of the backward replacement construction (Lemma 3 / Lemma B1). -/
def CoreProp (t : ℕ) : Prop :=
  ∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ] (σ : ρ → Strategy c IA OA) (p : ρ → ℝ)
    (κ : ρ → (Fin t → OA) → M → ℝ),
    (∀ r, 0 ≤ p r) → (∀ r ã m, 0 ≤ κ r ã m) → (∀ r ã, ∑ m, κ r ã m = 1) →
    (∀ r (ã : Fin t → OA), Function.Injective (cbox (σ r) ã)) →
    ∃ Q : ρ × M × Tab c IB OB → ℝ,
      (∀ ω, 0 ≤ Q ω) ∧
      (∀ r m, ∑ Ξ, Q (r, m, Ξ) = ∑ ã, Aw Pb σ p r ã * κ r ã m) ∧
      (∀ r m Ξ, Q (r, m, Ξ) ≠ 0 →
        ∃ ã : Fin t → OA, ∀ j, (Ξ j).isSome ↔ ∃ i, cbox (σ r) ã i = j) ∧
      (FuchsVdGraaf.entropy p + ∑ r, ∑ ã, Aw Pb σ p r ã * FuchsVdGraaf.entropy (κ r ã) +
          ∑ r, ∑ ã : Fin t → OA, Aw Pb σ p r ã * ∑ i, hB (Pb (cbox (σ r) ã i)) ≤
            FuchsVdGraaf.entropy Q) ∧
      (∀ (y : Fin c → IB) (b : Fin c → OB) r m,
        ∑ Ξ, (if Ev y b Ξ then Q (r, m, Ξ) else 0) =
          ∑ ã, Aw Pb σ p r ã * κ r ã m *
            ∏ i, chanW (Pb (cbox (σ r) ã i)) (cin (σ r) ã i) (y (cbox (σ r) ã i))
              (b (cbox (σ r) ã i)) (ã i)) ∧
      (∀ r (j : Fin c) (y : IB) (b : OB),
        ∑ m, ∑ Ξ, (if (∃ ξ, Ξ j = some ξ ∧ ξ y = b) then Q (r, m, Ξ) else 0) =
          margB (Pb j) b y * ∑ m, ∑ Ξ, (if (Ξ j).isSome then Q (r, m, Ξ) else 0))

lemma core_zero : CoreProp (M := M) (IB := IB) (OB := OB) Pb 0 := by
  unfold CoreProp
  intro ρ _ _ σ p κ hp0 hκ0 hκ1 _
  refine ⟨fun ω => if ω.2.2 = (fun _ => none) then p ω.1 * κ ω.1 default ω.2.1 else 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    simp only
    split_ifs
    · exact mul_nonneg (hp0 _) (hκ0 _ _ _)
    · exact le_refl 0
  · intro r m
    simp only
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Fintype.sum_unique]
    unfold Aw
    simp
  · intro r m Ξ h
    refine ⟨default, fun j => ?_⟩
    simp only at h
    split_ifs at h with hΞ
    · subst hΞ
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
      intro i; exact Fin.elim0 i
    · exact absurd rfl h
  · have eQ : FuchsVdGraaf.entropy (fun ω : ρ × M × Tab c IB OB =>
        if ω.2.2 = (fun _ => none) then p ω.1 * κ ω.1 default ω.2.1 else 0) =
        ∑ r, (phi (p r) + p r * FuchsVdGraaf.entropy (κ r default)) := by
      rw [entropy_eq_phi, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Fintype.sum_prod_type]
      have : ∀ m, ∑ Ξ : Tab c IB OB, phi (if Ξ = (fun _ => none) then p r * κ r default m else 0)
          = phi (p r * κ r default m) := by
        intro m
        rw [Finset.sum_eq_single (fun _ => none)]
        · rw [if_pos rfl]
        · intro Ξ _ hΞ; rw [if_neg hΞ, phi_zero]
        · simp
      simp only
      rw [Finset.sum_congr rfl (fun m _ => this m)]
      exact sum_phi_smul_prob _ (hκ0 r default) (hκ1 r default) _ (hp0 r)
    have e2 : ∀ r, ∑ ã : Fin 0 → OA, Aw Pb σ p r ã * FuchsVdGraaf.entropy (κ r ã) =
        p r * FuchsVdGraaf.entropy (κ r default) := by
      intro r
      rw [Fintype.sum_unique]
      unfold Aw
      simp
    rw [eQ, entropy_eq_phi p, Finset.sum_add_distrib, Finset.sum_congr rfl (fun r _ => e2 r)]
    simp
  · intro y b r m
    simp only
    rw [Finset.sum_eq_single (fun _ => none)]
    · rw [if_pos (Ev_none y b), if_pos rfl, Fintype.sum_unique]
      unfold Aw
      simp
    · intro Ξ _ hΞ
      rw [if_neg hΞ]; simp
    · simp
  · intro r j y b
    simp only
    have h1 : ∀ m (Ξ : Tab c IB OB), (if (∃ ξ, Ξ j = some ξ ∧ ξ y = b) then
        (if Ξ = (fun _ => none) then p r * κ r default m else 0) else 0) = 0 := by
      intro m Ξ
      split_ifs with h1 h2
      · subst h2; obtain ⟨ξ, hξ, _⟩ := h1; simp at hξ
      · rfl
      · rfl
    have h2 : ∀ m (Ξ : Tab c IB OB), (if (Ξ j).isSome then
        (if Ξ = (fun _ => none) then p r * κ r default m else 0) else 0) = 0 := by
      intro m Ξ
      split_ifs with h1 h2
      · subst h2; simp at h1
      · rfl
      · rfl
    simp only [h1, h2, Finset.sum_const_zero, mul_zero]

lemma core_succ (hNS : ∀ j, IsNonSignaling (Pb j)) (hG : ∀ j, GapProp (Pb j)) (t : ℕ)
    (ih : CoreProp (M := M) (IB := IB) (OB := OB) Pb t) :
    CoreProp (M := M) (IB := IB) (OB := OB) Pb (t + 1) := by
  unfold CoreProp at ih ⊢
  intro ρ _ _ σ p κ hp0 hκ0 hκ1 hinj
  have hNS' : ∀ r : ρ, IsNonSignaling ((fun r => Pb (σ r []).1) r) := fun r => hNS _
  have hG' : ∀ r : ρ, GapProp ((fun r => Pb (σ r []).1) r) := fun r => hG _
  have hp0' : ∀ ro : ρ × OA, 0 ≤ p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2) :=
    fun ro => mul_nonneg (hp0 _) (margA_nonneg' _ (hNS _) _ _)
  have hinj' : ∀ (ro : ρ × OA) (ã : Fin t → OA),
      Function.Injective (cbox ((fun ro : ρ × OA => shift (σ ro.1) ro.2) ro) ã) := by
    intro ro ã i j hij
    have h1 : cbox (σ ro.1) (Fin.cons ro.2 ã : Fin (t + 1) → OA) i.succ =
        cbox (σ ro.1) (Fin.cons ro.2 ã : Fin (t + 1) → OA) j.succ := by
      rw [cbox_cons_succ, cbox_cons_succ]; exact hij
    exact Fin.succ_injective _ (hinj ro.1 _ h1)
  obtain ⟨Q', hQ0, hQ1, hQ2, hQ3, hQ4, hQ5⟩ := ih (ρ × OA) (fun ro => shift (σ ro.1) ro.2)
    (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2))
    (fun ro ã m => κ ro.1 (Fin.cons ro.2 ã) m) hp0' (fun ro ã m => hκ0 _ _ _)
    (fun ro ã => hκ1 _ _) hinj'
  have hsupp : ∀ r o m Ξ, Q' ((r, o), m, Ξ) ≠ 0 → Ξ ((fun r => (σ r []).1) r) = none := by
    intro r o m Ξ h
    obtain ⟨ã, hã⟩ := hQ2 (r, o) m Ξ h
    show Ξ (σ r []).1 = none
    cases hΞ : Ξ (σ r []).1 with
    | none => rfl
    | some ξ =>
      exfalso
      have hs : (Ξ (σ r []).1).isSome = true := by rw [hΞ]; rfl
      obtain ⟨i, hi⟩ := (hã _).mp hs
      have h1 : cbox (σ r) (Fin.cons o ã : Fin (t + 1) → OA) i.succ =
          cbox (σ r) (Fin.cons o ã : Fin (t + 1) → OA) 0 := by
        rw [cbox_cons_succ, cbox_cons_zero]; exact hi
      exact Fin.succ_ne_zero i (hinj r _ h1)
  have hmar : ∀ r a, ∑ m, ∑ Ξ, Q' ((r, a), m, Ξ) = p r * margA ((fun r => Pb (σ r []).1) r) a ((fun r => (σ r []).2) r) := by
    intro r a
    rw [Finset.sum_congr rfl (fun m _ => hQ1 (r, a) m), Finset.sum_comm]
    simp only [← Finset.mul_sum, hκ1, mul_one]
    exact sum_Aw hNS _ _ (r, a)
  have hz : ∀ r o m Ξ, margA ((fun r => Pb (σ r []).1) r) o ((fun r => (σ r []).2) r) = 0 →
      Q' ((r, o), m, Ξ) = 0 := by
    intro r o m Ξ h
    have h1 := hmar r o
    rw [h, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => Finset.sum_nonneg
      (fun Ξ _ => hQ0 ((r, o), m, Ξ)))).mp h1 m (Finset.mem_univ m)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun Ξ _ => hQ0 ((r, o), m, Ξ))).mp h2 Ξ
      (Finset.mem_univ Ξ)
  refine ⟨stepQ (fun r => Pb (σ r []).1) (fun r => (σ r []).1) (fun r => (σ r []).2) Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stepQ_nonneg _ hNS' _ _ Q' hQ0
  · intro r m
    rw [stepQ_sum _ hNS' _ _ Q' hQ0 hz hsupp r m, sum_cons]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [hQ1 (r, o) m]
    refine Finset.sum_congr rfl (fun ã _ => ?_)
    rw [Aw_cons]
  · intro r m Ξ h
    obtain ⟨ξ, hξ, o, ho⟩ := stepQ_supp _ _ _ Q' hQ0 r m Ξ h
    obtain ⟨ã, hã⟩ := hQ2 (r, o) m _ ho
    refine ⟨Fin.cons o ã, fun j => ?_⟩
    rw [Fin.exists_fin_succ, cbox_cons_zero]
    simp only [cbox_cons_succ]
    by_cases hj : j = (σ r []).1
    · rw [hj, hξ]
      simp
    · have e1 : Ξ j = Function.update Ξ (σ r []).1 none j := (Function.update_of_ne hj _ _).symm
      rw [e1, hã j]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact absurd h.symm hj
        · exact h
  · have hS := stepQ_entropy (fun r => Pb (σ r []).1) hNS' hG' (fun r => (σ r []).2)
      (fun r => (σ r []).1) Q' hQ0 hsupp p hp0 hmar
    have ep' : FuchsVdGraaf.entropy (fun ro : ρ × OA =>
        p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) =
        FuchsVdGraaf.entropy p +
          ∑ r, p r * FuchsVdGraaf.entropy (fun a => margA (Pb (σ r []).1) a ((σ r []).2)) := by
      rw [entropy_eq_phi, entropy_eq_phi, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      exact sum_phi_smul_prob (fun a => margA (Pb (σ r []).1) a ((σ r []).2))
        (fun a => margA_nonneg' _ (hNS _) _ _) (margA_rows _ (hNS _) _) _ (hp0 r)
    have eD : ∑ ro : ρ × OA, ∑ ã : Fin t → OA,
        Aw Pb (fun ro : ρ × OA => shift (σ ro.1) ro.2)
          (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) ro ã *
          FuchsVdGraaf.entropy ((fun ro ã m => κ ro.1 (Fin.cons ro.2 ã) m) ro ã) =
        ∑ r, ∑ ã, Aw Pb σ p r ã * FuchsVdGraaf.entropy (κ r ã) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [sum_cons]
      refine Finset.sum_congr rfl (fun o _ => Finset.sum_congr rfl (fun ã _ => ?_))
      rw [Aw_cons]
    have eH : ∑ ro : ρ × OA, ∑ ã : Fin t → OA,
        Aw Pb (fun ro : ρ × OA => shift (σ ro.1) ro.2)
          (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) ro ã *
          ∑ i, hB (Pb (cbox ((fun ro : ρ × OA => shift (σ ro.1) ro.2) ro) ã i)) +
        ∑ r, p r * hB (Pb (σ r []).1) =
        ∑ r, ∑ ã : Fin (t + 1) → OA, Aw Pb σ p r ã * ∑ i, hB (Pb (cbox (σ r) ã i)) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [sum_cons]
      have hterm : ∀ (o : OA) (ã : Fin t → OA), Aw Pb σ p r (Fin.cons o ã : Fin (t + 1) → OA) *
          ∑ i, hB (Pb (cbox (σ r) (Fin.cons o ã : Fin (t + 1) → OA) i)) =
          Aw Pb (fun ro : ρ × OA => shift (σ ro.1) ro.2)
            (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) (r, o) ã *
            ∑ i, hB (Pb (cbox (shift (σ r) o) ã i)) +
          Aw Pb (fun ro : ρ × OA => shift (σ ro.1) ro.2)
            (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) (r, o) ã *
            hB (Pb (σ r []).1) := by
        intro o ã
        rw [Fin.sum_univ_succ, cbox_cons_zero, Aw_cons]
        simp only [cbox_cons_succ]
        ring
      simp only [hterm, Finset.sum_add_distrib]
      congr 1
      have hsA : ∀ o : OA, ∑ ã : Fin t → OA, Aw Pb (fun ro : ρ × OA => shift (σ ro.1) ro.2)
          (fun ro => p ro.1 * margA (Pb (σ ro.1 []).1) ro.2 ((σ ro.1 []).2)) (r, o) ã =
          p r * margA (Pb (σ r []).1) o ((σ r []).2) := fun o => sum_Aw hNS _ _ (r, o)
      simp only [← Finset.sum_mul, hsA]
      rw [← Finset.mul_sum, margA_rows _ (hNS _), mul_one]
    rw [ep', eD] at hQ3
    have e4 : ∑ r, p r * (hB ((fun r => Pb (σ r []).1) r) -
        FuchsVdGraaf.entropy (fun a => margA ((fun r => Pb (σ r []).1) r) a ((fun r => (σ r []).2) r))) =
        ∑ r, p r * hB (Pb (σ r []).1) -
          ∑ r, p r * FuchsVdGraaf.entropy (fun a => margA (Pb (σ r []).1) a ((σ r []).2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_); ring
    rw [e4] at hS
    linarith
  · intro y b r m
    rw [stepQ_ev _ hNS' _ _ Q' hQ0 hz hsupp r m y b, sum_cons]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [hQ4 y b (r, o) m, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ã _ => ?_)
    rw [Fin.prod_univ_succ, Aw_cons]
    simp only [Fin.cons_zero, Fin.cons_succ, cbox_cons_zero, cin_cons_zero, cbox_cons_succ,
      cin_cons_succ]
    ring
  · intro r j y b
    have hsum1 : ∑ m, ∑ Ξ, stepQ (fun r => Pb (σ r []).1) (fun r => (σ r []).1) (fun r => (σ r []).2) Q' (r, m, Ξ) =
        p r := by
      rw [Finset.sum_congr rfl (fun m _ => stepQ_sum _ hNS' _ _ Q' hQ0 hz hsupp r m),
        Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun o _ => hmar r o)]
      rw [← Finset.mul_sum, margA_rows _ (hNS _), mul_one]
    by_cases hj : j = (σ r []).1
    · subst hj
      have hL : ∀ m, ∑ Ξ, (if (∃ ξ, Ξ (σ r []).1 = some ξ ∧ ξ y = b) then
          stepQ (fun r => Pb (σ r []).1) (fun r => (σ r []).1) (fun r => (σ r []).2) Q' (r, m, Ξ) else 0) =
          ∑ Ξ, Vy (fun r => Pb (σ r []).1) (fun r => (σ r []).2) Q' r m Ξ y b :=
        fun m => stepQ_fix _ hNS' _ _ Q' hQ0 hz hsupp r m y b
      rw [Finset.sum_congr rfl (fun m _ => hL m)]
      have hR : ∀ m, ∑ Ξ, (if (Ξ (σ r []).1).isSome then
          stepQ (fun r => Pb (σ r []).1) (fun r => (σ r []).1) (fun r => (σ r []).2) Q' (r, m, Ξ) else 0) =
          ∑ Ξ, stepQ (fun r => Pb (σ r []).1) (fun r => (σ r []).1) (fun r => (σ r []).2) Q' (r, m, Ξ) := by
        intro m
        refine Finset.sum_congr rfl (fun Ξ _ => ?_)
        split_ifs with h
        · rfl
        · by_contra hne
          obtain ⟨ξ, hξ, _⟩ := stepQ_supp _ _ _ Q' hQ0 r m Ξ (Ne.symm hne)
          rw [hξ] at h; simp at h
      rw [Finset.sum_congr rfl (fun m _ => hR m), hsum1]
      unfold Vy
      beta_reduce
      have : ∀ m, ∑ Ξ : Tab c IB OB, ∑ o, chanW (Pb (σ r []).1) (σ r []).2 y b o * Q' ((r, o), m, Ξ) =
          ∑ o, chanW (Pb (σ r []).1) (σ r []).2 y b o * ∑ Ξ, Q' ((r, o), m, Ξ) := by
        intro m; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun m _ => this m), Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun o _ => by rw [hmar r o])]
      rw [← sumA_eq_margB (Pb (σ r []).1) (hNS _) b (σ r []).2 y, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      beta_reduce
      rw [← chanW_mul' (Pb (σ r []).1) (hNS _) (σ r []).2 y b o]; ring
    · have hinv1 : ∀ (Ξ : Tab c IB OB) v, (∃ ξ, Function.update Ξ (σ r []).1 v j =
          some ξ ∧ ξ y = b) ↔ (∃ ξ, Ξ j = some ξ ∧ ξ y = b) := by
        intro Ξ v
        rw [Function.update_of_ne hj]
      have hinv2 : ∀ (Ξ : Tab c IB OB) v,
          (Function.update Ξ (σ r []).1 v j).isSome ↔ (Ξ j).isSome := by
        intro Ξ v
        rw [Function.update_of_ne hj]
      rw [Finset.sum_congr rfl (fun m _ => stepQ_sum_ev (fun r => Pb (σ r []).1) hNS' (fun r => (σ r []).2)
        (fun r => (σ r []).1) Q' hQ0 hz hsupp r m (fun Ξ => ∃ ξ, Ξ j = some ξ ∧ ξ y = b) hinv1)]
      rw [Finset.sum_congr rfl (fun m _ => stepQ_sum_ev (fun r => Pb (σ r []).1) hNS' (fun r => (σ r []).2)
        (fun r => (σ r []).1) Q' hQ0 hz hsupp r m (fun Ξ => (Ξ j).isSome) hinv2)]
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun o _ => hQ5 (r, o) j y b), ← Finset.mul_sum,
        Finset.sum_comm (s := (Finset.univ : Finset M))]

theorem core (hNS : ∀ j, IsNonSignaling (Pb j)) (hG : ∀ j, GapProp (Pb j)) (t : ℕ) :
    CoreProp (M := M) (IB := IB) (OB := OB) Pb t := by
  induction t with
  | zero => exact core_zero
  | succ t ih => exact core_succ hNS hG t ih

end Core

/-! ## Part 5: formal strategies -/

section Formal

variable {c : ℕ} {I O : Type} [Fintype O] [DecidableEq O]

def chron (σ : Strategy c I O) (a : Fin c → O) : Fin c → O := fun i => a (Strategy.step σ a i).1

lemma take_ofFn_succ {n : ℕ} (f : Fin n → O) (i : ℕ) (hi : i < n) :
    (List.ofFn f).take (i + 1) = (List.ofFn f).take i ++ [f ⟨i, hi⟩] := by
  rw [List.take_add_one]
  simp [hi]

lemma hist_eq_pref (σ : Strategy c I O) (a : Fin c → O) (n : ℕ) (hn : n ≤ c) :
    Strategy.hist σ a n = pref (chron σ a) n := by
  induction n with
  | zero => simp [Strategy.hist, pref]
  | succ n ih =>
    have hn' : n < c := by omega
    have ih' := ih (by omega)
    show Strategy.hist σ a n ++ [a (σ (Strategy.hist σ a n)).1] = pref (chron σ a) (n + 1)
    rw [pref, take_ofFn_succ _ _ hn', ← pref, ← ih']
    rfl

lemma step_eq (σ : Strategy c I O) (a : Fin c → O) (i : Fin c) :
    Strategy.step σ a i = σ (pref (chron σ a) i) := by
  unfold Strategy.step; rw [hist_eq_pref σ a i i.isLt.le]

lemma step_fst (σ : Strategy c I O) (a : Fin c → O) (i : Fin c) :
    (Strategy.step σ a i).1 = cbox σ (chron σ a) i := by rw [step_eq]; rfl

lemma step_snd (σ : Strategy c I O) (a : Fin c → O) (i : Fin c) :
    (Strategy.step σ a i).2 = cin σ (chron σ a) i := by rw [step_eq]; rfl

variable {σ : Strategy c I O} (hσ : Strategy.IsValid σ)
include hσ

lemma step_bij (a : Fin c → O) : Function.Bijective (fun i : Fin c => (Strategy.step σ a i).1) :=
  Finite.injective_iff_bijective.mp (hσ a)

lemma chron_inj : Function.Injective (chron σ) := by
  intro a a' h
  have hh : ∀ n ≤ c, Strategy.hist σ a n = Strategy.hist σ a' n := fun n hn => by
    rw [hist_eq_pref σ a n hn, hist_eq_pref σ a' n hn, h]
  have hs : ∀ i : Fin c, Strategy.step σ a i = Strategy.step σ a' i := fun i => by
    unfold Strategy.step; rw [hh i i.isLt.le]
  funext j
  obtain ⟨i, hi⟩ := (step_bij hσ a).2 j
  simp only at hi
  have e1 : a j = chron σ a i := by simp only [chron]; rw [hi]
  have e2 : a' j = chron σ a' i := by simp only [chron]; rw [← hs i, hi]
  rw [e1, e2, h]

lemma chron_bij : Function.Bijective (chron σ) := Finite.injective_iff_bijective.mp (chron_inj hσ)

lemma cinj (ã : Fin c → O) : Function.Injective (cbox σ ã) := by
  obtain ⟨a, rfl⟩ := (chron_bij hσ).2 ã
  intro i j hij
  apply hσ a
  simp only [step_fst]
  exact hij

lemma cbox_bij (ã : Fin c → O) : Function.Bijective (cbox σ ã) :=
  Finite.injective_iff_bijective.mp (cinj hσ ã)

lemma inputOf_step [Nonempty I] (a : Fin c → O) (i : Fin c) :
    Strategy.inputOf σ a (Strategy.step σ a i).1 = (Strategy.step σ a i).2 := by
  unfold Strategy.inputOf
  have h : ∃ i' : Fin c, (Strategy.step σ a i').1 = (Strategy.step σ a i).1 := ⟨i, rfl⟩
  rw [dif_pos h]
  have : h.choose = i := hσ a h.choose_spec
  rw [this]

lemma prod_reindex {R : Type} [CommMonoid R] (a : Fin c → O) (F : Fin c → R) :
    ∏ j, F j = ∏ i : Fin c, F (Strategy.step σ a i).1 :=
  (Fintype.prod_bijective (fun i : Fin c => (Strategy.step σ a i).1) (step_bij hσ a)
    (fun i : Fin c => F (Strategy.step σ a i).1) F (fun i => rfl)).symm

end Formal

section BobRun

variable {c : ℕ} {I O : Type} [Fintype O] [DecidableEq O] [Nonempty O]

/-- Bob's chronological history when he reads his outcomes off the table `ξ`. -/
def bl (τ : Strategy c I O) (ξ : Fin c → I → O) : ℕ → List O
  | 0 => []
  | n + 1 => bl τ ξ n ++ [ξ (τ (bl τ ξ n)).1 (τ (bl τ ξ n)).2]

def bβ (τ : Strategy c I O) (ξ : Fin c → I → O) : Fin c → O :=
  fun i => ξ (τ (bl τ ξ i)).1 (τ (bl τ ξ i)).2

lemma bl_eq_pref (τ : Strategy c I O) (ξ : Fin c → I → O) (n : ℕ) (hn : n ≤ c) :
    bl τ ξ n = pref (bβ τ ξ) n := by
  induction n with
  | zero => simp [bl, pref]
  | succ n ih =>
    have hn' : n < c := by omega
    have ih' := ih (by omega)
    show bl τ ξ n ++ [ξ (τ (bl τ ξ n)).1 (τ (bl τ ξ n)).2] = pref (bβ τ ξ) (n + 1)
    rw [pref, take_ofFn_succ _ _ hn', ← pref, ← ih']
    rfl

lemma bβ_eq (τ : Strategy c I O) (ξ : Fin c → I → O) (i : Fin c) :
    bβ τ ξ i = ξ (cbox τ (bβ τ ξ) i) (cin τ (bβ τ ξ) i) := by
  unfold cbox cin
  rw [← bl_eq_pref τ ξ i i.isLt.le]
  rfl

/-- Bob's outcome vector (indexed by box) when reading his outcomes off `ξ`. -/
noncomputable def bo (τ : Strategy c I O) (ξ : Fin c → I → O) : Fin c → O :=
  Function.invFun (chron τ) (bβ τ ξ)

variable {τ : Strategy c I O} (hτ : Strategy.IsValid τ)
include hτ

lemma chron_bo (ξ : Fin c → I → O) : chron τ (bo τ ξ) = bβ τ ξ :=
  Function.invFun_eq ((chron_bij hτ).2 (bβ τ ξ))

lemma bo_iff [Nonempty I] (ξ : Fin c → I → O) (b : Fin c → O) :
    bo τ ξ = b ↔ ∀ j, ξ j (Strategy.inputOf τ b j) = b j := by
  constructor
  · intro h j
    have hc : chron τ b = bβ τ ξ := by rw [← h]; exact chron_bo hτ ξ
    obtain ⟨i, hi⟩ := (step_bij hτ b).2 j
    simp only at hi
    rw [← hi, inputOf_step hτ b i]
    have e1 : b (Strategy.step τ b i).1 = chron τ b i := rfl
    rw [e1, step_fst, step_snd, hc, bβ_eq τ ξ i]
  · intro h
    have hh : ∀ n ≤ c, Strategy.hist τ b n = bl τ ξ n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn' : n < c := by omega
        have ih' := ih (by omega)
        show Strategy.hist τ b n ++ [b (τ (Strategy.hist τ b n)).1] =
          bl τ ξ n ++ [ξ (τ (bl τ ξ n)).1 (τ (bl τ ξ n)).2]
        rw [← ih']
        have := h (Strategy.step τ b (⟨n, hn'⟩ : Fin c)).1
        rw [inputOf_step hτ b ⟨n, hn'⟩] at this
        unfold Strategy.step at this
        simp only at this
        rw [this]
    have hc : chron τ b = bβ τ ξ := by
      funext i
      have := h (Strategy.step τ b i).1
      rw [inputOf_step hτ b i] at this
      unfold chron bβ
      rw [← this]
      unfold Strategy.step
      rw [hh i i.isLt.le]
    unfold bo
    rw [← hc]
    exact Function.leftInverse_invFun (chron_inj hτ) b

end BobRun


/-! ## Part 6: assembly (generalised Lemma 3) -/

section Assembly

lemma sum_full {c : ℕ} {X : Type} [Fintype X] [DecidableEq X] (f : (Fin c → Option X) → ℝ)
    (hf : ∀ Ξ, f Ξ ≠ 0 → ∀ j, (Ξ j).isSome) :
    ∑ Ξ, f Ξ = ∑ ξ : Fin c → X, f (fun j => some (ξ j)) := by
  have hinj : Function.Injective (fun ξ : Fin c → X => fun j => some (ξ j)) := by
    intro ξ ξ' h; funext j; exact Option.some_injective _ (congrFun h j)
  symm
  rw [← Finset.sum_image (fun ξ _ ξ' _ h => hinj h)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro Ξ _ hΞ
  by_contra hne
  apply hΞ
  have hs := hf Ξ hne
  refine Finset.mem_image.mpr ⟨fun j => (Ξ j).get (hs j), Finset.mem_univ _, ?_⟩
  funext j; simp

lemma law_12 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (p : α × β × γ → ℝ) (a : α) (b : β) :
    law p (fun t => (t.1, t.2.1)) (a, b) = ∑ g, p (a, b, g) := by
  unfold law
  simp only [Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb; simp [hb]
    · simp
  · intro a' _ ha; simp [ha]
  · simp

lemma law_13 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (p : α × β × γ → ℝ) (a : α) (g : γ) :
    law p (fun t => (t.1, t.2.2)) (a, g) = ∑ b, p (a, b, g) := by
  unfold law
  simp only [Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg; simp [hg]
    · simp
  · intro a' _ ha; simp [ha]
  · simp

lemma law_1 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (p : α × β → ℝ) (a : α) :
    law p (fun t => t.1) a = ∑ b, p (a, b) := by
  unfold law
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha; simp [ha]
  · simp

lemma law_id {α : Type} [Fintype α] [DecidableEq α] (p : α → ℝ) :
    law p (fun t => t) = p := by
  funext a; unfold law; simp

lemma law_2 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (p : α × β × γ → ℝ) (b : β) :
    law p (fun t => t.2.1) b = ∑ a, ∑ g, p (a, b, g) := by
  unfold law
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [hb]
  · simp

lemma law_3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (p : α × β × γ → ℝ) (g : γ) :
    law p (fun t => t.2.2) g = ∑ a, ∑ b, p (a, b, g) := by
  unfold law
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg; simp [hg]
  · simp

lemma law_perm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (p : α × β × γ → ℝ) (a : α) (b : β) (g : γ) :
    law p (fun ω => (ω.2.2, (ω.1, ω.2.1))) (g, (a, b)) = p (a, b, g) := by
  unfold law
  rw [Finset.sum_eq_single (a, b, g)]
  · simp
  · intro ω _ hω
    rw [if_neg]
    intro h
    apply hω
    obtain ⟨a', b', g'⟩ := ω
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2.1, h.2.2]
  · simp

lemma law_sum_one {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α] (p : Ω → ℝ)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → α) : ∑ a, law p X a = 1 := by
  unfold law
  rw [Finset.sum_comm, ← hp1]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

/-- Subadditivity of entropy over the coordinates of a function-valued variable. -/
lemma ent_pi_le {Ω ι β : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → ι → β) :
    ent p X ≤ ∑ i, ent p (fun ω => X ω i) := by
  set q : (ι → β) → ℝ := law p X with hq
  set qi : ι → β → ℝ := fun i => law p (fun ω => X ω i) with hqi
  have hq0 : ∀ x, 0 ≤ q x := fun x => law_nonneg p hp0 X x
  have hqi0 : ∀ i b, 0 ≤ qi i b := fun i b => law_nonneg p hp0 _ b
  have hq1 : ∑ x, q x = 1 := law_sum_one p hp1 X
  have hqi1 : ∀ i, ∑ b, qi i b = 1 := fun i => law_sum_one p hp1 _
  -- marginals
  have hmarg : ∀ i b, qi i b = ∑ x, if x i = b then q x else 0 := by
    intro i b
    rw [hqi, hq]
    exact law_comp p X (fun x => x i) b
  have hle : ∀ x i, q x ≤ qi i (x i) := by
    intro x i
    rw [hmarg i (x i)]
    have := Finset.single_le_sum (f := fun x' => if x' i = x i then q x' else 0)
      (fun x' _ => by split_ifs <;> simp [hq0]) (Finset.mem_univ x)
    simpa using this
  set w : (ι → β) → ℝ := fun x => ∏ i, qi i (x i) with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => Finset.prod_nonneg (fun i _ => hqi0 i _)
  have hw1 : ∑ x, w x = 1 := by
    rw [hw]; simp only
    rw [sum_prod_pi (fun i b => qi i b)]
    simp [hqi1]
  have hsupp : ∀ x, 0 < q x → 0 < w x := fun x hx =>
    Finset.prod_pos (fun i _ => lt_of_lt_of_le hx (hle x i))
  have hg := gibbs q w hq0 hw0 hsupp
  rw [hw1, hq1, sub_self, zero_div] at hg
  -- expand logs
  have hterm : ∀ x, q x * Real.logb 2 (w x / q x) =
      q x * (∑ i, Real.logb 2 (qi i (x i))) - q x * Real.logb 2 (q x) := by
    intro x
    rcases (hq0 x).eq_or_lt with h | h
    · rw [← h]; simp
    · have hwx := hsupp x h
      rw [Real.logb_div hwx.ne' h.ne', mul_sub]
      congr 2
      rw [hw]; simp only
      unfold Real.logb
      rw [Real.log_prod (fun i _ => (lt_of_lt_of_le h (hle x i)).ne'), Finset.sum_div]
  simp only [hterm, Finset.sum_sub_distrib] at hg
  have hcross : ∀ i, ∑ x, q x * Real.logb 2 (qi i (x i)) = ∑ b, qi i b * Real.logb 2 (qi i b) := by
    intro i
    simp only [hmarg i, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (x i)]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
    · simp
  have hL : ∑ x, q x * (∑ i, Real.logb 2 (qi i (x i))) = ∑ i, ∑ b, qi i b * Real.logb 2 (qi i b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => hcross i)
  rw [hL] at hg
  unfold ent FuchsVdGraaf.entropy
  rw [← hq]
  have e : ∀ i, law p (fun ω => X ω i) = qi i := fun i => rfl
  simp only [e]
  rw [Finset.sum_neg_distrib]
  linarith

end Assembly


section GL3

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {c : ℕ} {Pb : Fin c → Behavior IA IB OA OB}

/-- Alice's side law of a (generalised) deterministic protocol. -/
noncomputable def ALaw (Pb : Fin c → Behavior IA IB OA OB) {ρ M : Type} (pρ : ρ → ℝ)
    (alice : ρ → Strategy c IA OA) (chan : ρ → (Fin c → OA) → M → ℝ) :
    ρ × (Fin c → OA) × M → ℝ :=
  fun ω => pρ ω.1 * chan ω.1 ω.2.1 ω.2.2 *
    ∏ j, margA (Pb j) (ω.2.1 j) (Strategy.inputOf (alice ω.1) ω.2.1 j)

/-- The full law of a (generalised) deterministic protocol, for Bob's strategy family `bob`. -/
noncomputable def BLaw (Pb : Fin c → Behavior IA IB OA OB) {ρ M : Type} (pρ : ρ → ℝ)
    (alice : ρ → Strategy c IA OA) (chan : ρ → (Fin c → OA) → M → ℝ)
    (bob : M → Strategy c IB OB) : ρ × (Fin c → OA) × (Fin c → OB) × M → ℝ :=
  fun ω => pρ ω.1 * chan ω.1 ω.2.1 ω.2.2.2 *
    ∏ j, Pb j (ω.2.1 j) (ω.2.2.1 j) (Strategy.inputOf (alice ω.1) ω.2.1 j)
      (Strategy.inputOf (bob ω.2.2.2) ω.2.2.1 j)

lemma prod_alice {I O R : Type} [Fintype O] [DecidableEq O] [Nonempty I] [CommMonoid R]
    {σ : Strategy c I O} (hσ : Strategy.IsValid σ) (a : Fin c → O)
    (F : Fin c → O → I → R) :
    ∏ j, F j (a j) (Strategy.inputOf σ a j) =
      ∏ i, F (cbox σ (chron σ a) i) (chron σ a i) (cin σ (chron σ a) i) := by
  rw [prod_reindex hσ a]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have e : a (Strategy.step σ a i).1 = chron σ a i := rfl
  rw [inputOf_step hσ a i, e, step_fst, step_snd]

theorem GL3 (hNS : ∀ j, IsNonSignaling (Pb j)) (hG : ∀ j, GapProp (Pb j)) {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M]
    [DecidableEq M] (pρ : ρ → ℝ) (hp : IsProbVec pρ) (alice : ρ → Strategy c IA OA)
    (halice : ∀ r, Strategy.IsValid (alice r)) (chan : ρ → (Fin c → OA) → M → ℝ)
    (hch0 : ∀ r a m, 0 ≤ chan r a m) (hch1 : ∀ r a, ∑ m, chan r a m = 1) :
    ∃ Q : ρ × M × (Fin c → IB → OB) → ℝ, IsProbVec Q ∧
      law Q (fun t => (t.1, t.2.1)) = law (ALaw Pb pρ alice chan) (fun t => (t.1, t.2.2)) ∧
      mi Q (fun t => t.1) (fun t => t.2) ≤
        mi (ALaw Pb pρ alice chan) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) ∧
      ∀ (bob : M → Strategy c IB OB), (∀ m, Strategy.IsValid (bob m)) → ∀ r m b,
        ∑ ξ, (if bo (bob m) ξ = b then Q (r, m, ξ) else 0) =
          ∑ a, BLaw Pb pρ alice chan bob (r, a, b, m) := by
  obtain ⟨uc, huc⟩ : ∃ uc : ρ → (Fin c → OA) → (Fin c → OA),
      uc = fun r => Function.invFun (chron (alice r)) := ⟨_, rfl⟩
  have huc1 : ∀ r ã, chron (alice r) (uc r ã) = ã := fun r ã => by
    rw [huc]; exact Function.invFun_eq ((chron_bij (halice r)).2 ã)
  have huc2 : ∀ r a, uc r (chron (alice r) a) = a := fun r a => by
    rw [huc]; exact Function.leftInverse_invFun (chron_inj (halice r)) a
  obtain ⟨Q, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5⟩ := core (M := M) (IB := IB) (OB := OB) hNS hG c ρ alice
    pρ (fun r ã m => chan r (uc r ã) m) hp.1 (fun r ã m => hch0 _ _ _) (fun r ã => hch1 _ _)
    (fun r ã => cinj (halice r) ã)
  have hfull : ∀ r m Ξ, Q (r, m, Ξ) ≠ 0 → ∀ j, (Ξ j).isSome := by
    intro r m Ξ h j
    obtain ⟨ã, hã⟩ := hQ2 r m Ξ h
    obtain ⟨i, hi⟩ := (cbox_bij (halice r) ã).2 j
    exact (hã j).mpr ⟨i, hi⟩
  have hAL : ∀ r a m, ALaw Pb pρ alice chan (r, a, m) =
      Aw Pb alice pρ r (chron (alice r) a) * chan r a m := by
    intro r a m
    unfold ALaw Aw
    simp only
    rw [prod_alice (halice r) a (fun j o x => margA (Pb j) o x)]
    ring
  have hreidx : ∀ r (F : (Fin c → OA) → ℝ), ∑ a, F a = ∑ ã, F (uc r ã) := by
    intro r F
    exact (Fintype.sum_bijective (uc r) ⟨fun x y h => by rw [← huc1 r x, ← huc1 r y, h],
      fun a => ⟨chron (alice r) a, huc2 r a⟩⟩ _ _ (fun _ => rfl)).symm
  have hmargQ : ∀ r m, ∑ Ξ, Q (r, m, Ξ) = ∑ a, ALaw Pb pρ alice chan (r, a, m) := by
    intro r m
    rw [hQ1 r m, hreidx r (fun a => ALaw Pb pρ alice chan (r, a, m))]
    refine Finset.sum_congr rfl (fun ã _ => ?_)
    rw [hAL, huc1]
  have hsumr : ∀ r, ∑ m, ∑ Ξ, Q (r, m, Ξ) = pρ r := by
    intro r
    rw [Finset.sum_congr rfl (fun m _ => hQ1 r m), Finset.sum_comm]
    simp only [← Finset.mul_sum, hch1, mul_one]
    exact sum_Aw hNS alice pρ r
  have hfullsum : ∀ r m, ∑ ξ : Fin c → IB → OB, Q (r, m, fun j => some (ξ j)) =
      ∑ Ξ, Q (r, m, Ξ) := fun r m =>
    (sum_full (fun Ξ => Q (r, m, Ξ)) (fun Ξ h => hfull r m Ξ h)).symm
  have hAL0 : ∀ ω, 0 ≤ ALaw Pb pρ alice chan ω := fun ω =>
    mul_nonneg (mul_nonneg (hp.1 _) (hch0 _ _ _)) (Finset.prod_nonneg (fun j _ => margA_nonneg' _ (hNS _) _ _))
  set Qt : ρ × M × (Fin c → IB → OB) → ℝ := fun t => Q (t.1, t.2.1, fun j => some (t.2.2 j))
    with hQt
  have hQt0 : ∀ t, 0 ≤ Qt t := fun t => hQ0 _
  have hQt1 : ∑ t, Qt t = 1 := by
    rw [Fintype.sum_prod_type]
    have : ∀ r, ∑ z : M × (Fin c → IB → OB), Qt (r, z) = pρ r := by
      intro r
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl (fun m _ => hfullsum r m)]
      exact hsumr r
    rw [Finset.sum_congr rfl (fun r _ => this r)]
    exact hp.2
  refine ⟨Qt, ⟨hQt0, hQt1⟩, ?_, ?_, ?_⟩
  · funext x
    obtain ⟨r, m⟩ := x
    rw [law_12, law_13]
    rw [hfullsum r m, hmargQ r m]
  · -- (a) entropy of R
    have ea : ent Qt (fun t => t.1) = FuchsVdGraaf.entropy pρ := by
      unfold ent
      congr 1
      funext r
      rw [law_1, Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl (fun m _ => hfullsum r m)]
      exact hsumr r
    -- (b) joint entropy
    have eb : ent Qt (fun t => (t.1, t.2)) = FuchsVdGraaf.entropy Q := by
      unfold ent
      rw [show (fun t : ρ × M × (Fin c → IB → OB) => (t.1, t.2)) = fun t => t from rfl, law_id]
      rw [entropy_eq_phi, entropy_eq_phi, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      exact (sum_full (fun Ξ => phi (Q (r, m, Ξ)))
        (fun Ξ h => hfull r m Ξ (fun h0 => h (by rw [h0, phi_zero])))).symm
    -- marginal law of a single table entry
    have hlawξ : ∀ (j : Fin c) (y : IB), law Qt (fun t => t.2.2 j y) = fun b => margB (Pb j) b y := by
      intro j y
      funext b
      have h5' : ∀ r, ∑ m, ∑ ξ : Fin c → IB → OB, (if ξ j y = b then Qt (r, m, ξ) else 0) =
          margB (Pb j) b y * pρ r := by
        intro r
        have h5 := hQ5 r j y b
        have L : ∀ m, ∑ Ξ, (if ∃ ξ', Ξ j = some ξ' ∧ ξ' y = b then Q (r, m, Ξ) else 0) =
            ∑ ξ : Fin c → IB → OB, (if ξ j y = b then Qt (r, m, ξ) else 0) := by
          intro m
          rw [sum_full (fun Ξ => if ∃ ξ', Ξ j = some ξ' ∧ ξ' y = b then Q (r, m, Ξ) else 0)
            (fun Ξ h => by
              split_ifs at h
              · exact hfull r m Ξ h
              · exact absurd rfl h)]
          refine Finset.sum_congr rfl (fun ξ _ => ?_)
          have hiff : (∃ ξ', some (ξ j) = some ξ' ∧ ξ' y = b) ↔ ξ j y = b :=
            ⟨fun ⟨ξ', h1, h2⟩ => by
              simp only [Option.some.injEq] at h1
              rw [h1]; exact h2, fun h => ⟨ξ j, rfl, h⟩⟩
          by_cases hb : ξ j y = b
          · rw [if_pos (hiff.mpr hb), if_pos hb]
          · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb]
        have R : ∀ m, ∑ Ξ, (if (Ξ j).isSome then Q (r, m, Ξ) else 0) = ∑ Ξ, Q (r, m, Ξ) := by
          intro m
          refine Finset.sum_congr rfl (fun Ξ _ => ?_)
          split_ifs with h
          · rfl
          · by_contra hne
            exact h (hfull r m Ξ (Ne.symm hne) j)
        rw [Finset.sum_congr rfl (fun m _ => L m), Finset.sum_congr rfl (fun m _ => R m),
          hsumr r] at h5
        exact h5
      unfold law
      rw [Fintype.sum_prod_type]
      have : ∀ r, ∑ z : M × (Fin c → IB → OB), (if (r, z).2.2 j y = b then Qt (r, z) else 0) =
          margB (Pb j) b y * pρ r := by
        intro r
        rw [Fintype.sum_prod_type]
        exact h5' r
      rw [Finset.sum_congr rfl (fun r _ => this r), ← Finset.mul_sum, hp.2, mul_one]
    -- (c) subadditivity
    have ec : ent Qt (fun t => t.2) ≤ ent Qt (fun t => t.2.1) + ∑ j, hB (Pb j) := by
      rw [show (fun t : ρ × M × (Fin c → IB → OB) => t.2) =
        fun t => (t.2.1, t.2.2) from rfl]
      refine le_trans (subadd Qt hQt0 hQt1 _ _) ?_
      have s2 := ent_pi_le Qt hQt0 hQt1 (fun t => t.2.2)
      have s3 : ∀ j, ent Qt (fun t => t.2.2 j) ≤ hB (Pb j) := by
        intro j
        refine le_trans (ent_pi_le Qt hQt0 hQt1 (fun t => t.2.2 j)) ?_
        unfold hB
        apply le_of_eq
        refine Finset.sum_congr rfl (fun y _ => ?_)
        unfold ent
        rw [hlawξ j y]
      have s4 : ∑ j : Fin c, ent Qt (fun t => t.2.2 j) ≤ ∑ j, hB (Pb j) :=
        Finset.sum_le_sum (fun j _ => s3 j)
      linarith
    -- (d) the right-hand side
    have ed : mi (ALaw Pb pρ alice chan) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) =
        ent (ALaw Pb pρ alice chan) (fun ω => ω.2.2) -
          ∑ r, ∑ ã, Aw Pb alice pρ r ã * FuchsVdGraaf.entropy (fun m => chan r (uc r ã) m) := by
      rw [mi_swap]
      congr 1
      rw [condEnt_gam _ hAL0, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hreidx r (fun a => Gam (fun m => law (ALaw Pb pρ alice chan)
        (fun ω => (ω.2.2, (ω.1, ω.2.1))) (m, (r, a))))]
      refine Finset.sum_congr rfl (fun ã _ => ?_)
      simp only [law_perm, hAL, huc1]
      exact Gam_smul_prob _ (fun m => hch0 _ _ m) (hch1 _ _) _
        (Aw_nonneg hNS alice pρ hp.1 r ã)
    -- (e) the law of M'
    have ee : ent Qt (fun t => t.2.1) = ent (ALaw Pb pρ alice chan) (fun ω => ω.2.2) := by
      unfold ent
      congr 1
      funext m
      rw [law_2, law_3]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hfullsum r m, hmargQ r m]
    have h3 := hQ3
    have hH : ∑ r, ∑ ã : Fin c → OA, Aw Pb alice pρ r ã * ∑ i, hB (Pb (cbox (alice r) ã i)) =
        ∑ j, hB (Pb j) := by
      have e : ∀ r (ã : Fin c → OA), ∑ i, hB (Pb (cbox (alice r) ã i)) = ∑ j, hB (Pb j) :=
        fun r ã => Fintype.sum_bijective _ (cbox_bij (halice r) ã) _ _ (fun i => rfl)
      simp only [e, ← Finset.sum_mul, sum_Aw hNS]
      rw [hp.2, one_mul]
    rw [hH] at h3
    rw [ed]
    unfold mi
    rw [ea, eb]
    linarith
  · intro bob hbob r m b
    obtain ⟨y, hy⟩ : ∃ y : Fin c → IB, y = fun j => Strategy.inputOf (bob m) b j := ⟨_, rfl⟩
    have e1 : ∀ ξ : Fin c → IB → OB, (bo (bob m) ξ = b) ↔ Ev y b (fun j => some (ξ j)) := by
      intro ξ
      rw [bo_iff (hbob m) ξ b, hy]
      constructor
      · intro h j ξ' hj
        simp only [Option.some.injEq] at hj
        rw [← hj]; exact h j
      · intro h j; exact h j (ξ j) rfl
    have e2 : ∑ ξ : Fin c → IB → OB, (if bo (bob m) ξ = b then Qt (r, m, ξ) else 0) =
        ∑ Ξ, (if Ev y b Ξ then Q (r, m, Ξ) else 0) := by
      rw [sum_full (fun Ξ => if Ev y b Ξ then Q (r, m, Ξ) else 0) (fun Ξ h => by
        split_ifs at h with h1
        · exact hfull r m Ξ h
        · exact absurd rfl h)]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      by_cases hb : bo (bob m) ξ = b
      · rw [if_pos hb, if_pos ((e1 ξ).mp hb)]
      · rw [if_neg hb, if_neg (fun h => hb ((e1 ξ).mpr h))]
    rw [e2, hQ4 y b r m, hreidx r (fun a => BLaw Pb pρ alice chan bob (r, a, b, m))]
    refine Finset.sum_congr rfl (fun ã _ => ?_)
    unfold BLaw Aw
    simp only
    have hyj : ∀ j, Strategy.inputOf (bob m) b j = y j := fun j => by rw [hy]
    simp only [hyj]
    have hP' : ∀ j, Pb j (uc r ã j) (b j) (Strategy.inputOf (alice r) (uc r ã) j) (y j) =
        margA (Pb j) (uc r ã j) (Strategy.inputOf (alice r) (uc r ã) j) *
          chanW (Pb j) (Strategy.inputOf (alice r) (uc r ã) j) (y j) (b j) (uc r ã j) := by
      intro j; rw [← chanW_mul' (Pb j) (hNS j)]; ring
    rw [Finset.prod_congr rfl (fun j _ => hP' j)]
    rw [prod_alice (halice r) (uc r ã) (fun j o x => margA (Pb j) o x * chanW (Pb j) x (y j) (b j) o)]
    rw [huc1, Finset.prod_mul_distrib]
    ring

end GL3


section Push

lemma law_push {ρ M T A B γ : Type} [Fintype ρ] [Fintype M] [Fintype T] [Fintype A] [Fintype B]
    [Fintype γ] [DecidableEq B] [DecidableEq γ]
    (Q : ρ × M × T → ℝ) (L : ρ × A × B × M → ℝ) (bo' : M → T → B)
    (h : ∀ r m b, ∑ ξ, (if bo' m ξ = b then Q (r, m, ξ) else 0) = ∑ a, L (r, a, b, m))
    (G : ρ → M → B → γ) :
    law Q (fun t => G t.1 t.2.1 (bo' t.2.1 t.2.2)) = law L (fun ω => G ω.1 ω.2.2.2 ω.2.2.1) := by
  funext v
  unfold law
  have key : ∀ r m, ∑ ξ, (if G r m (bo' m ξ) = v then Q (r, m, ξ) else 0) =
      ∑ b, ∑ a, (if G r m b = v then L (r, a, b, m) else 0) := by
    intro r m
    have e : ∀ ξ, (if G r m (bo' m ξ) = v then Q (r, m, ξ) else 0) =
        ∑ b, (if bo' m ξ = b then (if G r m b = v then Q (r, m, ξ) else 0) else 0) := by
      intro ξ
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl (fun ξ _ => e ξ), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : G r m b = v
    · simp only [hb, if_true]
      exact h r m b
    · simp [hb]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_congr rfl (fun m _ => key r m)]
  rw [Finset.sum_comm]
  have e2 : ∀ b : B, ∑ m : M, ∑ a : A, (if G r m b = v then L (r, a, b, m) else 0) =
      ∑ a : A, ∑ m : M, (if G r m b = v then L (r, a, b, m) else 0) := fun b => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun b _ => e2 b)]
  exact Finset.sum_comm

end Push


/-! ## Part 7: information causality from the generalised Lemma 3 -/

section ICtools

variable {Ω α β γ δ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma mi_equivX' {α' : Type} [Fintype α'] [DecidableEq α'] (p : Ω → ℝ) (X : Ω → α)
    (X' : Ω → α') (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') : mi p X Y = mi p X' Y := by
  unfold mi
  rw [ent_equiv p X X' h, ent_equiv p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; rw [h ω ω'])]

lemma cmi_comm (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi p X Y Z = cmi p Y X Z := by
  unfold cmi
  rw [ent_equiv p (fun ω => (X ω, Y ω, Z ω)) (fun ω => (Y ω, X ω, Z ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
  ring

lemma cmi_mono2 (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (f : β → δ) : cmi p X (fun ω => f (Y ω)) Z ≤ cmi p X Y Z := by
  rw [cmi_comm p X, cmi_comm p X Y]
  exact cmi_mono p hp Y X Z f

lemma chain_mi (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) {m k : ℕ} (R : Ω → (Fin m → Fin k))
    (Y : Ω → β) :
    ∑ s, cmi p (fun ω => R ω s) Y (fun ω => prefixOf (R ω) s) = mi p R Y := by
  have h1 : ∀ s, cmi p (fun ω => R ω s) Y (fun ω => prefixOf (R ω) s) =
      condEnt p (fun ω => R ω s) (fun ω => prefixOf (R ω) s) -
        condEnt p (fun ω => R ω s) (fun ω => (prefixOf (R ω) s, Y ω)) := by
    intro s
    rw [cmi_eq]
    congr 1
    apply condEnt_equivZ
    intro ω ω'; simp only [Prod.mk.injEq]; tauto
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_sub_distrib, ← chain_unit p R,
    ← chain p R Y, condEnt_unit, ent_unit p hp1]
  unfold mi condEnt
  ring

lemma ent_of_law {Ω' : Type} [Fintype Ω'] (p : Ω → ℝ) (q : Ω' → ℝ) (W : Ω → α) (W' : Ω' → α)
    (h : law p W = law q W') (F : α → δ) :
    ent p (fun ω => F (W ω)) = ent q (fun ω => F (W' ω)) := by
  unfold ent; congr 1; funext d; rw [law_comp p W F d, law_comp q W' F d, h]

lemma cmi_of_law {Ω' β1 β2 β3 : Type} [Fintype Ω'] [Fintype β1] [DecidableEq β1] [Fintype β2]
    [DecidableEq β2] [Fintype β3] [DecidableEq β3]
    (p : Ω → ℝ) (q : Ω' → ℝ) (W : Ω → α) (W' : Ω' → α) (h : law p W = law q W')
    (f : α → β1) (g : α → β2) (k : α → β3) :
    cmi p (fun ω => f (W ω)) (fun ω => g (W ω)) (fun ω => k (W ω)) =
      cmi q (fun ω => f (W' ω)) (fun ω => g (W' ω)) (fun ω => k (W' ω)) := by
  simp only [cmi]
  rw [ent_of_law p q W W' h (fun w => (f w, k w)), ent_of_law p q W W' h (fun w => (g w, k w)),
    ent_of_law p q W W' h (fun w => (f w, g w, k w)), ent_of_law p q W W' h k]

end ICtools

section ICgen

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {c : ℕ} {Pb : Fin c → Behavior IA IB OA OB}

theorem ic_gen (hNS : ∀ j, IsNonSignaling (Pb j)) (hG : ∀ j, GapProp (Pb j)) {ρ M : Type} [Fintype ρ] [DecidableEq ρ] [Fintype M]
    [DecidableEq M] (pρ : ρ → ℝ) (hp : IsProbVec pρ) (alice : ρ → Strategy c IA OA)
    (halice : ∀ r, Strategy.IsValid (alice r)) (chan : ρ → (Fin c → OA) → M → ℝ)
    (hch0 : ∀ r a m, 0 ≤ chan r a m) (hch1 : ∀ r a, ∑ m, chan r a m = 1)
    {n k : ℕ} (Rv : ρ → (Fin n → Fin k)) (bob : Fin n → M → Strategy c IB OB)
    (hbob : ∀ s m, Strategy.IsValid (bob s m)) (guess : Fin n → M → (Fin c → OB) → Fin k) :
    (∑ s, cmi (BLaw Pb pρ alice chan (bob s)) (fun ω => Rv ω.1 s)
        (fun ω => guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf (Rv ω.1) s) ≤
      mi (ALaw Pb pρ alice chan) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)) ∧
    (∑ s, cmi (BLaw Pb pρ alice chan (bob s)) (fun ω => Rv ω.1 s)
        (fun ω => (ω.2.2.2, guess s ω.2.2.2 ω.2.2.1)) (fun ω => prefixOf (Rv ω.1) s) ≤
      mi (ALaw Pb pρ alice chan) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)) := by
  obtain ⟨Q, ⟨hQ0, hQ1⟩, -, hQ3, hQ4⟩ :=
    GL3 (IB := IB) (OB := OB) hNS hG pρ hp alice halice chan hch0 hch1
  have hlaw : ∀ s, law Q (fun t => (t.1, t.2.1, bo (bob s t.2.1) t.2.2)) =
      law (BLaw Pb pρ alice chan (bob s)) (fun ω => (ω.1, ω.2.2.2, ω.2.2.1)) := fun s =>
    law_push Q _ (fun m ξ => bo (bob s m) ξ) (hQ4 (bob s) (hbob s)) (fun r m b => (r, m, b))
  have hchain : ∑ s, cmi Q (fun t => Rv t.1 s) (fun t => t.2) (fun t => prefixOf (Rv t.1) s) ≤
      mi (ALaw Pb pρ alice chan) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) := by
    rw [chain_mi Q hQ1 (fun t => Rv t.1) (fun t => t.2)]
    exact le_trans (mi_mono Q hQ0 (fun t => t.1) (fun t => t.2) Rv) hQ3
  constructor
  · refine le_trans (Finset.sum_le_sum (fun s _ => ?_)) hchain
    have e := cmi_of_law (BLaw Pb pρ alice chan (bob s)) Q _ _ (hlaw s).symm
      (fun w => Rv w.1 s) (fun w => guess s w.2.1 w.2.2) (fun w => prefixOf (Rv w.1) s)
    calc cmi (BLaw Pb pρ alice chan (bob s)) (fun ω => Rv ω.1 s)
          (fun ω => guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf (Rv ω.1) s)
        = cmi Q (fun t => Rv t.1 s) (fun t => guess s t.2.1 (bo (bob s t.2.1) t.2.2))
            (fun t => prefixOf (Rv t.1) s) := e
      _ ≤ cmi Q (fun t => Rv t.1 s) (fun t => t.2) (fun t => prefixOf (Rv t.1) s) :=
          cmi_mono2 Q hQ0 (fun t => Rv t.1 s) (fun t => t.2) (fun t => prefixOf (Rv t.1) s)
            (fun z => guess s z.1 (bo (bob s z.1) z.2))
  · refine le_trans (Finset.sum_le_sum (fun s _ => ?_)) hchain
    have e := cmi_of_law (BLaw Pb pρ alice chan (bob s)) Q _ _ (hlaw s).symm
      (fun w => Rv w.1 s) (fun w => (w.2.1, guess s w.2.1 w.2.2)) (fun w => prefixOf (Rv w.1) s)
    calc cmi (BLaw Pb pρ alice chan (bob s)) (fun ω => Rv ω.1 s)
          (fun ω => (ω.2.2.2, guess s ω.2.2.2 ω.2.2.1)) (fun ω => prefixOf (Rv ω.1) s)
        = cmi Q (fun t => Rv t.1 s) (fun t => (t.2.1, guess s t.2.1 (bo (bob s t.2.1) t.2.2)))
            (fun t => prefixOf (Rv t.1) s) := e
      _ ≤ cmi Q (fun t => Rv t.1 s) (fun t => t.2) (fun t => prefixOf (Rv t.1) s) :=
          cmi_mono2 Q hQ0 (fun t => Rv t.1 s) (fun t => t.2) (fun t => prefixOf (Rv t.1) s)
            (fun z => (z.1, guess s z.1 (bo (bob s z.1) z.2)))

end ICgen

section General

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {n k c d d' : ℕ}
variable {Pb : Fin c → Behavior IA IB OA OB}

def eG (π : Protocol n k c d d' IA IB OA OB) :
    GenΩ π ≃ (Fin π.KA × (Fin n → Fin k)) × (Fin c → OA) × (Fin c → OB) × (Fin π.KB × Fin d')
    where
  toFun ω := ((ω.1, ω.2.2.1), ω.2.2.2.1, ω.2.2.2.2.1, (ω.2.1, ω.2.2.2.2.2))
  invFun t := (t.1.1, t.2.2.2.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2.2)
  left_inv ω := rfl
  right_inv t := rfl

def eA3 (π : Protocol n k c d d' IA IB OA OB) :
    (Fin π.KA × (Fin n → Fin k)) × (Fin c → OA) × (Fin π.KB × Fin d') ≃
      Fin π.KB × ((Fin π.KA × (Fin n → Fin k)) × (Fin c → OA) × Fin d') where
  toFun t := (t.2.2.1, (t.1, t.2.1, t.2.2.2))
  invFun v := (v.2.1, v.2.2.1, (v.1, v.2.2.2))
  left_inv t := rfl
  right_inv v := rfl

def eA2 (π : Protocol n k c d d' IA IB OA OB) :
    Fin π.KA × (Fin n → Fin k) × (Fin c → OA) × Fin d' ≃
      (Fin π.KA × (Fin n → Fin k)) × (Fin c → OA) × Fin d' where
  toFun ω := ((ω.1, ω.2.1), ω.2.2.1, ω.2.2.2)
  invFun u := (u.1.1, u.1.2, u.2.1, u.2.2)
  left_inv ω := rfl
  right_inv u := rfl

noncomputable def QaG (Pb : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) :
    (Fin π.KA × (Fin n → Fin k)) × (Fin c → OA) × Fin d' → ℝ :=
  fun u => π.wA u.1.1 * pR u.1.2 * π.chan (π.enc u.1.2 (π.recX u.1.1 u.1.2 u.2.1) u.2.1) u.2.2 *
    ∏ l, margA (Pb l) (u.2.1 l) (Strategy.inputOf (π.alice u.1.1 u.1.2) u.2.1 l)

lemma box_sum_one (hNS : ∀ j, IsNonSignaling (Pb j)) {σ : Strategy c IA OA}
    (hσ : Strategy.IsValid σ) :
    ∑ a : Fin c → OA, ∏ l, margA (Pb l) (a l) (Strategy.inputOf σ a l) = 1 := by
  rw [Finset.sum_congr rfl (fun a _ => prod_alice hσ a (fun j o x => margA (Pb j) o x))]
  rw [Fintype.sum_bijective (chron σ) (chron_bij hσ)
    (fun a => ∏ i, margA (Pb (cbox σ (chron σ a) i)) (chron σ a i) (cin σ (chron σ a) i))
    (fun ã => ∏ i, margA (Pb (cbox σ ã i)) (ã i) (cin σ ã i)) (fun a => rfl)]
  exact sum_adapt hNS c σ

theorem rhs_gen (hNS : ∀ j, IsNonSignaling (Pb j))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' IA IB OA OB) (hπ : π.IsValid) :
    mi (ALaw Pb (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2)
        (fun t => π.alice t.1 t.2)
        (fun t a (z : Fin π.KB × Fin d') => π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2))
      (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) = genRHS Pb pR π := by
  obtain ⟨hwA, hwB, hA, -, hch0, hch1⟩ := hπ
  have hbox : ∀ i r, ∑ a : Fin c → OA, ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice i r) a l) = 1 :=
    fun i r => box_sum_one hNS (hA i r)
  have hQ0 : ∀ u, 0 ≤ QaG Pb pR π u := fun u =>
    mul_nonneg (mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _)) (hch0 _ _))
      (Finset.prod_nonneg (fun l _ => margA_nonneg' _ (hNS _) _ _))
  have hQ1 : ∑ u, QaG Pb pR π u = 1 := by
    unfold QaG
    rw [Fintype.sum_prod_type]
    have : ∀ t : Fin π.KA × (Fin n → Fin k), ∑ v : (Fin c → OA) × Fin d', π.wA (t, v).1.1 *
        pR (t, v).1.2 * π.chan (π.enc (t, v).1.2 (π.recX (t, v).1.1 (t, v).1.2 (t, v).2.1)
          (t, v).2.1) (t, v).2.2 *
        ∏ l, margA (Pb l) ((t, v).2.1 l) (Strategy.inputOf (π.alice (t, v).1.1 (t, v).1.2) (t, v).2.1 l)
        = π.wA t.1 * pR t.2 := by
      intro t
      rw [Fintype.sum_prod_type]
      simp only
      have h2 : ∀ a : Fin c → OA, ∑ m : Fin d', π.wA t.1 * pR t.2 *
          π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) m *
          ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice t.1 t.2) a l) =
          π.wA t.1 * pR t.2 * ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice t.1 t.2) a l) := by
        intro a
        rw [← Finset.sum_mul, ← Finset.mul_sum, hch1, mul_one]
      rw [Finset.sum_congr rfl (fun a _ => h2 a), ← Finset.mul_sum, hbox, mul_one]
    rw [Finset.sum_congr rfl (fun t _ => this t), Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hpR.2, mul_one]
    exact hwA.2
  have hb : mi (ALaw Pb (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2)
        (fun t => π.alice t.1 t.2)
        (fun t a (z : Fin π.KB × Fin d') => π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2))
      (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) =
      mi (fun v : Fin π.KB × ((Fin π.KA × (Fin n → Fin k)) × (Fin c → OA) × Fin d') =>
          π.wB v.1 * QaG Pb pR π v.2) (fun v => (v.2.1, v.2.2.1)) (fun v => (v.1, v.2.2.2)) := by
    apply mi_transport (eA3 π)
    · intro t
      obtain ⟨⟨i, r⟩, a, ⟨j, m⟩⟩ := t
      simp only [eA3, Equiv.coe_fn_mk, ALaw, QaG]
      ring
    · intro t; rfl
    · intro t; rfl
  have hc := mi_prod_indep π.wB hwB (QaG Pb pR π) hQ0 hQ1 (fun u => (u.1, u.2.1)) (fun u => u.2.2)
  have hd : mi (genAliceLaw Pb pR π) (fun ω => ((ω.1, ω.2.1), ω.2.2.1))
      (fun ω => ω.2.2.2) = mi (QaG Pb pR π) (fun u => (u.1, u.2.1)) (fun u => u.2.2) := by
    apply mi_transport (eA2 π)
    · intro ω
      obtain ⟨i, r, a, m⟩ := ω
      simp only [eA2, Equiv.coe_fn_mk, genAliceLaw, QaG]
    · intro ω; rfl
    · intro ω; rfl
  have he : mi (genAliceLaw Pb pR π) (fun ω => ((ω.1, ω.2.1), ω.2.2.1))
      (fun ω => ω.2.2.2) =
      mi (genAliceLaw Pb pR π) (fun ω => (ω.1, ω.2.1, ω.2.2.1))
        (fun ω => ω.2.2.2) := by
    apply mi_equivX'
    intro ω ω'; simp only [Prod.mk.injEq]; tauto
  have hf : mi (genAliceLaw Pb pR π) (fun ω => (ω.1, ω.2.1, ω.2.2.1))
      (fun ω => ω.2.2.2) =
      mi (genAliceLaw Pb pR π)
        (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1)) (fun ω => ω.2.2.2) := by
    rw [mi_swap, mi_swap]
    congr 1
    have hp0 : ∀ ω, 0 ≤ genAliceLaw Pb pR π ω := by
      intro ω
      unfold genAliceLaw
      refine mul_nonneg (mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _)) (hch0 _ _)) ?_
      exact Finset.prod_nonneg (fun l _ => margA_nonneg' _ (hNS _) _ _)
    refine condEnt_markov _ hp0 (fun ω => ω.2.2.2) (fun ω => (ω.1, ω.2.1, ω.2.2.1))
      (fun x => (x.2.1, π.recX x.1 x.2.1 x.2.2, x.2.2))
      (fun x => π.wA x.1 * pR x.2.1 *
        ∏ l, margA (Pb l) (x.2.2 l) (Strategy.inputOf (π.alice x.1 x.2.1) x.2.2 l))
      (fun x => mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _))
        (Finset.prod_nonneg (fun l _ => margA_nonneg' _ (hNS _) _ _)))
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
  unfold genRHS
  rw [hb, hc, ← hd, he, hf]

end General


/-! ## Part 8: extreme boxes, kernels, mixtures -/

section Ext

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

lemma margA_det (α : IA → OA) (β : IB → OB) (a : OA) (x : IA) :
    margA (detBehavior α β) a x = if a = α x then 1 else 0 := by
  unfold margA detBehavior
  have : ∀ y : IB, ∑ b : OB, (if a = α x then (1 : ℝ) else 0) * (if b = β y then 1 else 0) =
      if a = α x then 1 else 0 := by
    intro y; rw [← Finset.mul_sum]; simp
  rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card IB : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := IB)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma ns_det (α : IA → OA) (β : IB → OB) : IsNonSignaling (detBehavior α β) := by
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · unfold detBehavior; split_ifs <;> norm_num
  · unfold detBehavior
    simp only [← Finset.mul_sum]
    simp
  · unfold detBehavior
    simp only [← Finset.sum_mul]
    simp
  · unfold detBehavior
    simp only [← Finset.mul_sum]
    simp

lemma Gam_point {X : Type} [Fintype X] (x0 : X) (v : ℝ) :
    Gam (fun x => if x = x0 then v else 0) = 0 := by
  unfold Gam
  have hs : ∑ x' : X, (if x' = x0 then v else 0) = v := by simp
  rw [hs]
  apply Finset.sum_eq_zero
  intro x _
  beta_reduce
  split_ifs with h
  · by_cases hv : v = 0
    · simp [hv]
    · rw [div_self hv]; simp
  · simp

lemma gapProp_det (α : IA → OA) (β : IB → OB) : GapProp (detBehavior α β) := by
  intro x Z _ μ c hc hμ0 hμ1
  have hW : ∀ y z b, ∑ a, chanW (detBehavior α β) x y b a * μ z a =
      if b = β y then μ z (α x) else 0 := by
    intro y z b
    rw [Finset.sum_eq_single (α x)]
    · unfold chanW
      rw [margA_det]
      unfold detBehavior
      split_ifs <;> simp_all
    · intro a _ ha
      unfold chanW
      rw [margA_det, if_neg ha, div_zero, zero_mul]
    · simp
  have h0 : ∀ y, gap (fun z b => ∑ a, chanW (detBehavior α β) x y b a * μ z a) = 0 := by
    intro y
    simp only [hW]
    unfold gap
    have e1 : (fun b => ∑ z, (if b = β y then μ z (α x) else 0)) =
        fun b => if b = β y then ∑ z, μ z (α x) else 0 := by
      funext b; split_ifs <;> simp
    rw [e1, Gam_point]
    simp [Gam_point]
  simp only [h0, Finset.sum_const_zero]
  exact gap_nonneg μ hμ0

lemma gapProp_CC (P : Behavior IA IB OA OB) (hP : ContractionCriterion P) : GapProp P := by
  intro x Z _ μ c hc hμ0 hμ1
  obtain ⟨hNS, hmarg, η, hη0, hηs, hη⟩ := hP
  rcases hc.eq_or_lt with h0 | hpos
  · have hz : ∀ z a, μ z a = 0 := by
      intro z a
      have h1 := hμ1 a
      rw [← h0, zero_mul] at h1
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hμ0 z a)).mp h1 z (Finset.mem_univ z)
    have e1 : μ = fun _ _ => 0 := by funext z a; exact hz z a
    subst e1
    simp [gap, Gam_zero]
  · set ch : Z → OA → ℝ := fun z a => μ z a / (c * margA P a x) with hch
    have hch0 : ∀ z a, 0 ≤ ch z a := fun z a =>
      div_nonneg (hμ0 z a) (mul_nonneg hpos.le (hmarg a x).le)
    have hch1 : ∀ a, ∑ z, ch z a = 1 := by
      intro a
      rw [hch]
      simp only
      rw [← Finset.sum_div, hμ1 a, div_self (mul_pos hpos (hmarg a x)).ne']
    have hcg : ∀ y, gap (fun z b => ∑ a, chanW P x y b a * μ z a) ≤ η x y * gap μ := by
      intro y
      have := contr_gap P hNS hmarg η hη x y c hpos.le ch hch0 hch1
      have e1 : (fun z b => ∑ a, c * ch z a * P a b x y) =
          (fun z b => ∑ a, chanW P x y b a * μ z a) := by
        funext z b
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hch]; unfold chanW
        field_simp [(hmarg a x).ne', hpos.ne']
      have e2 : (fun z a => c * margA P a x * ch z a) = μ := by
        funext z a; rw [hch]; field_simp [(hmarg a x).ne', hpos.ne']
      rw [e1, e2] at this
      exact this
    have hg0 := gap_nonneg μ hμ0
    calc ∑ y, gap (fun z b => ∑ a, chanW P x y b a * μ z a) ≤ ∑ y, η x y * gap μ :=
          Finset.sum_le_sum (fun y _ => hcg y)
      _ = (∑ y, η x y) * gap μ := by rw [Finset.sum_mul]
      _ ≤ 1 * gap μ := mul_le_mul_of_nonneg_right (hηs x) hg0
      _ = gap μ := one_mul _

end Ext

section Kern

variable {c : ℕ} {I O : Type} [Fintype O]

lemma sum_adaptK (K : Fin c → I → O → ℝ) (hK : ∀ j x, ∑ o, K j x o = 1) (t : ℕ) :
    ∀ σ : Strategy c I O, ∑ ã : Fin t → O, ∏ i, K (cbox σ ã i) (cin σ ã i) (ã i) = 1 := by
  induction t with
  | zero => intro σ; simp
  | succ t ih =>
    intro σ
    rw [sum_cons]
    have : ∀ o, ∑ ã' : Fin t → O, ∏ i, K (cbox σ (Fin.cons o ã' : Fin (t + 1) → O) i)
        (cin σ (Fin.cons o ã' : Fin (t + 1) → O) i) ((Fin.cons o ã' : Fin (t + 1) → O) i) =
        K (σ []).1 (σ []).2 o := by
      intro o
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cin_cons_zero, cin_cons_succ,
        cbox_cons_zero, cbox_cons_succ]
      rw [← Finset.mul_sum, ih (shift σ o), mul_one]
    rw [Finset.sum_congr rfl (fun o _ => this o)]
    exact hK _ _

lemma box_sumK [DecidableEq O] [Nonempty I] (K : Fin c → I → O → ℝ) (hK : ∀ j x, ∑ o, K j x o = 1)
    {σ : Strategy c I O} (hσ : Strategy.IsValid σ) :
    ∑ o : Fin c → O, ∏ l, K l (Strategy.inputOf σ o l) (o l) = 1 := by
  rw [Finset.sum_congr rfl (fun a _ => prod_alice hσ a (fun j o x => K j x o))]
  rw [Fintype.sum_bijective (chron σ) (chron_bij hσ)
    (fun a => ∏ i, K (cbox σ (chron σ a) i) (cin σ (chron σ a) i) (chron σ a i))
    (fun ã => ∏ i, K (cbox σ ã i) (cin σ ã i) (ã i)) (fun a => rfl)]
  exact sum_adaptK K hK c σ

end Kern

section Mix

variable {Λ Ω α β γ : Type} [Fintype Λ] [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  {dα : DecidableEq α} {dβ : DecidableEq β} {dγ : DecidableEq γ}

lemma law_mix (q : Λ → ℝ) (p : Λ → Ω → ℝ) (W : Ω → α) (v : α) :
    law (fun ω => ∑ l, q l * p l ω) W v = ∑ l, q l * law (p l) W v := by
  unfold law
  calc ∑ ω, (if W ω = v then ∑ l, q l * p l ω else 0)
      = ∑ ω, ∑ l, q l * (if W ω = v then p l ω else 0) := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        split_ifs <;> simp
    _ = ∑ l, ∑ ω, q l * (if W ω = v then p l ω else 0) := Finset.sum_comm
    _ = ∑ l, q l * ∑ ω, (if W ω = v then p l ω else 0) := by simp only [Finset.mul_sum]

/-- Convexity of the conditional mutual information in a mixture whose `(X, Z)`-law does not
depend on the mixture index (concavity of `H(X | Y, Z)`). -/
lemma cmi_mix (q : Λ → ℝ) (hq : IsProbVec q) (p : Λ → Ω → ℝ) (hp0 : ∀ l ω, 0 ≤ p l ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (L : α × γ → ℝ)
    (hXZ : ∀ l, law (p l) (fun ω => (X ω, Z ω)) = L) :
    cmi (fun ω => ∑ l, q l * p l ω) X Y Z ≤ ∑ l, q l * cmi (p l) X Y Z := by
  have hm0 : ∀ ω, 0 ≤ ∑ l, q l * p l ω := fun ω =>
    Finset.sum_nonneg (fun l _ => mul_nonneg (hq.1 l) (hp0 l ω))
  have h1 : condEnt (fun ω => ∑ l, q l * p l ω) X Z = ∑ l, q l * condEnt (p l) X Z := by
    have hlaw : law (fun ω => ∑ l, q l * p l ω) (fun ω => (X ω, Z ω)) = L := by
      funext v
      rw [law_mix]
      simp only [hXZ]
      rw [← Finset.sum_mul, hq.2, one_mul]
    have e : ∀ l, condEnt (p l) X Z = condEnt (fun ω => ∑ l, q l * p l ω) X Z := fun l =>
      condEnt_congr (p l) _ (hp0 l) hm0 X Z X Z (by rw [hXZ l, hlaw])
    simp only [e]
    rw [← Finset.sum_mul, hq.2, one_mul]
  have h2 : ∑ l, q l * condEnt (p l) X (fun ω => (Y ω, Z ω)) ≤
      condEnt (fun ω => ∑ l, q l * p l ω) X (fun ω => (Y ω, Z ω)) := by
    rw [condEnt_gam _ hm0]
    simp only [condEnt_gam _ (hp0 _), Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro yz _
    have e : (fun x => law (fun ω => ∑ l, q l * p l ω) (fun ω => (X ω, (Y ω, Z ω))) (x, yz)) =
        fun x => ∑ l, q l * law (p l) (fun ω => (X ω, (Y ω, Z ω))) (x, yz) := by
      funext x; rw [law_mix]
    rw [e]
    calc ∑ l, q l * Gam (fun x => law (p l) (fun ω => (X ω, (Y ω, Z ω))) (x, yz))
        = ∑ l, Gam (fun x => q l * law (p l) (fun ω => (X ω, (Y ω, Z ω))) (x, yz)) :=
          Finset.sum_congr rfl (fun l _ => (Gam_smul _ _ (hq.1 l)).symm)
      _ ≤ Gam (fun x => ∑ l, q l * law (p l) (fun ω => (X ω, (Y ω, Z ω))) (x, yz)) :=
          Gam_sum Finset.univ (fun l x => q l * law (p l) (fun ω => (X ω, (Y ω, Z ω))) (x, yz))
            (fun l x => mul_nonneg (hq.1 l) (law_nonneg _ (hp0 l) _ _))
  rw [cmi_eq]
  simp only [cmi_eq, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Concavity of the mutual information in the input law for a fixed channel. -/
lemma mi_mix (q : Λ → ℝ) (hq : IsProbVec q) (p : Λ → Ω → ℝ) (hp0 : ∀ l ω, 0 ≤ p l ω)
    (hp1 : ∀ l, ∑ ω, p l ω = 1) (U : Ω → α) (V : Ω → β) (K : β → α → ℝ)
    (hK0 : ∀ v u, 0 ≤ K v u)
    (hK : ∀ l v u, law (p l) (fun ω => (V ω, U ω)) (v, u) = law (p l) U u * K v u) :
    ∑ l, q l * mi (p l) U V ≤ mi (fun ω => ∑ l, q l * p l ω) U V := by
  have hm0 : ∀ ω, 0 ≤ ∑ l, q l * p l ω := fun ω =>
    Finset.sum_nonneg (fun l _ => mul_nonneg (hq.1 l) (hp0 l ω))
  have hm1 : ∑ ω, ∑ l, q l * p l ω = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hp1, mul_one]
    exact hq.2
  have hGe : ∀ (w : β → ℝ), (∀ v, 0 ≤ w v) → ∑ v, w v = 1 → FuchsVdGraaf.entropy w = Gam w := by
    intro w hw0 hw1
    rw [Gam_eq_ent w hw0, hw1]
    simp
  have h1 : ∑ l, q l * ent (p l) V ≤ ent (fun ω => ∑ l, q l * p l ω) V := by
    unfold ent
    have e : law (fun ω => ∑ l, q l * p l ω) V = fun v => ∑ l, q l * law (p l) V v := by
      funext v; rw [law_mix]
    rw [e, hGe _ (fun v => Finset.sum_nonneg (fun l _ => mul_nonneg (hq.1 l)
      (law_nonneg _ (hp0 l) _ _))) (by rw [← e]; exact law_sum_one _ hm1 V)]
    have e2 : ∀ l, FuchsVdGraaf.entropy (law (p l) V) = Gam (law (p l) V) := fun l =>
      hGe _ (fun v => law_nonneg _ (hp0 l) _ _) (law_sum_one _ (hp1 l) V)
    simp only [e2]
    calc ∑ l, q l * Gam (law (p l) V) = ∑ l, Gam (fun v => q l * law (p l) V v) :=
          Finset.sum_congr rfl (fun l _ => (Gam_smul _ _ (hq.1 l)).symm)
      _ ≤ Gam (fun v => ∑ l, q l * law (p l) V v) :=
          Gam_sum Finset.univ (fun l v => q l * law (p l) V v)
            (fun l v => mul_nonneg (hq.1 l) (law_nonneg _ (hp0 l) _ _))
  have h2 : condEnt (fun ω => ∑ l, q l * p l ω) V U = ∑ l, q l * condEnt (p l) V U := by
    rw [condEnt_gam _ hm0]
    simp only [condEnt_gam _ (hp0 _)]
    have e : ∀ u, (fun v => law (fun ω => ∑ l, q l * p l ω) (fun ω => (V ω, U ω)) (v, u)) =
        fun v => (∑ l, q l * law (p l) U u) * K v u := by
      intro u; funext v
      rw [law_mix]
      simp only [hK]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_); ring
    have e' : ∀ l u, (fun v => law (p l) (fun ω => (V ω, U ω)) (v, u)) =
        fun v => law (p l) U u * K v u := by
      intro l u; funext v; rw [hK]
    simp only [e, e']
    have hs : ∀ (cc : ℝ) (u : α), 0 ≤ cc → Gam (fun v => cc * K v u) = cc * Gam (fun v => K v u) :=
      fun cc u hc => Gam_smul (fun v => K v u) cc hc
    rw [Finset.sum_congr rfl (fun u _ => hs _ u (Finset.sum_nonneg (fun l _ =>
      mul_nonneg (hq.1 l) (law_nonneg _ (hp0 l) _ _))))]
    have hs2 : ∀ l, ∑ u, Gam (fun v => law (p l) U u * K v u) =
        ∑ u, law (p l) U u * Gam (fun v => K v u) := fun l =>
      Finset.sum_congr rfl (fun u _ => hs _ u (law_nonneg _ (hp0 l) _ _))
    simp only [hs2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun u _ => ?_))
    ring
  rw [mi_swap, Finset.sum_congr rfl (fun l _ => by rw [mi_swap])]
  rw [h2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end Mix

section GenIC

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {n k c d d' : ℕ}
variable {Pb : Fin c → Behavior IA IB OA OB}

theorem ic_general_both (hNS : ∀ j, IsNonSignaling (Pb j)) (hG : ∀ j, GapProp (Pb j))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' IA IB OA OB) (hπ : π.IsValid) :
    genLHS Pb pR π ≤ genRHS Pb pR π ∧ genLHS_MG Pb pR π ≤ genRHS Pb pR π := by
  have hπ' := hπ
  obtain ⟨hwA, hwB, hA, hB, hch0, hch1⟩ := hπ
  have hpρ : IsProbVec (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2) := by
    refine ⟨fun t => mul_nonneg (hwA.1 _) (hpR.1 _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hpR.2, mul_one]
    exact hwA.2
  have hch0' : ∀ (t : Fin π.KA × (Fin n → Fin k)) (a : Fin c → OA) (z : Fin π.KB × Fin d'),
      0 ≤ π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2 :=
    fun t a z => mul_nonneg (hwB.1 _) (hch0 _ _)
  have hch1' : ∀ (t : Fin π.KA × (Fin n → Fin k)) (a : Fin c → OA),
      ∑ z : Fin π.KB × Fin d', π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2 = 1 := by
    intro t a
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hch1, mul_one]
    exact hwB.2
  have hic := ic_gen hNS hG _ hpρ (fun t => π.alice t.1 t.2) (fun t => hA t.1 t.2) _ hch0' hch1'
    (fun t => t.2) (fun s z => π.bob z.1 s z.2) (fun s z => hB z.1 s z.2)
    (fun s z b => π.guess z.1 s z.2 b)
  rw [← rhs_gen hNS pR hpR π hπ']
  have hpq : ∀ s (ω : GenΩ π), BLaw Pb (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2)
      (fun t => π.alice t.1 t.2)
      (fun t a (z : Fin π.KB × Fin d') => π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2)
      (fun z => π.bob z.1 s z.2) (eG π ω) = genLaw Pb pR π s ω := by
    intro s ω
    obtain ⟨i, j, r, a, b, m⟩ := ω
    simp only [eG, Equiv.coe_fn_mk, BLaw, genLaw]
    ring
  have hB0 : ∀ s ω, 0 ≤ BLaw Pb (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2)
      (fun t => π.alice t.1 t.2)
      (fun t a (z : Fin π.KB × Fin d') => π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2)
      (fun z => π.bob z.1 s z.2) ω := by
    intro s ω
    unfold BLaw
    exact mul_nonneg (mul_nonneg (hpρ.1 _) (hch0' _ _ _))
      (Finset.prod_nonneg (fun j _ => (hNS j).1 _ _ _ _))
  constructor
  · refine le_trans (le_of_eq ?_) hic.1
    unfold genLHS
    refine Finset.sum_congr rfl (fun s _ => ?_)
    exact T2.cmi_transport (eG π) _ _ (hpq s) _ _ _ _ _ _ (fun ω => rfl) (fun ω => rfl)
      (fun ω => rfl)
  · unfold genLHS_MG
    refine le_trans (Finset.sum_le_sum (fun s _ => ?_)) hic.2
    rw [T2.cmi_transport (eG π) _ _ (hpq s) (fun ω => ω.2.2.1 s)
      (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1))
      (fun ω => prefixOf ω.2.2.1 s) (fun ω => ω.1.2 s)
      (fun ω => (ω.2.2.2.2, π.guess ω.2.2.2.1 s ω.2.2.2.2 ω.2.2.1))
      (fun ω => prefixOf ω.1.2 s) (fun ω => rfl) (fun ω => rfl) (fun ω => rfl)]
    exact cmi_mono2 _ (hB0 s) (fun ω => ω.1.2 s)
      (fun ω => (ω.2.2.2, π.guess ω.2.2.2.1 s ω.2.2.2.2 ω.2.2.1))
      (fun ω => prefixOf ω.1.2 s) (fun z => (z.1.2, z.2))

lemma bob_sum (hNS : ∀ l, IsNonSignaling (Pb l)) {τ : Strategy c IB OB} (hτ : τ.IsValid)
    (a : Fin c → OA) (x : Fin c → IA) :
    ∑ b : Fin c → OB, ∏ l, Pb l (a l) (b l) (x l) (Strategy.inputOf τ b l) =
      ∏ l, margA (Pb l) (a l) (x l) := by
  have e : ∀ b : Fin c → OB, ∏ l, Pb l (a l) (b l) (x l) (Strategy.inputOf τ b l) =
      (∏ l, margA (Pb l) (a l) (x l)) *
        ∏ l, chanW (Pb l) (x l) (Strategy.inputOf τ b l) (b l) (a l) := by
    intro b
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [← chanW_mul' (Pb l) (hNS l)]; ring
  rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.mul_sum]
  by_cases h : ∀ l, margA (Pb l) (a l) (x l) ≠ 0
  · have hb := box_sumK (fun l y bb => chanW (Pb l) (x l) y bb (a l))
      (fun l y => chanW_sum' (Pb l) (hNS l) (x l) y (a l) (h l)) hτ
    rw [hb, mul_one]
  · push_neg at h
    obtain ⟨l, hl⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hl, zero_mul]

lemma genLaw_rmarg (hNS : ∀ l, IsNonSignaling (Pb l)) (pR : (Fin n → Fin k) → ℝ)
    (π : Protocol n k c d d' IA IB OA OB) (hπ : π.IsValid) (s : Fin n) :
    law (genLaw Pb pR π s) (fun ω => ω.2.2.1) = pR := by
  obtain ⟨hwA, hwB, hA, hB, hch0, hch1⟩ := hπ
  have hb : ∀ i j r a m', ∑ b : Fin c → OB, genLaw Pb pR π s (i, j, r, a, b, m') =
      π.wA i * π.wB j * pR r * π.chan (π.enc r (π.recX i r a) a) m' *
        ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice i r) a l) := by
    intro i j r a m'
    unfold genLaw
    simp only
    rw [← Finset.mul_sum, bob_sum hNS (hB j s m') a _]
  have hm : ∀ i j r a, ∑ m' : Fin d', ∑ b : Fin c → OB, genLaw Pb pR π s (i, j, r, a, b, m') =
      π.wA i * π.wB j * pR r *
        ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice i r) a l) := by
    intro i j r a
    simp only [hb]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hch1, mul_one]
  have ha : ∀ i j r, ∑ a : Fin c → OA, ∑ m' : Fin d', ∑ b : Fin c → OB,
      genLaw Pb pR π s (i, j, r, a, b, m') = π.wA i * π.wB j * pR r := by
    intro i j r
    simp only [hm]
    rw [← Finset.mul_sum, box_sum_one hNS (hA i r), mul_one]
  funext r
  unfold law
  simp only [Fintype.sum_prod_type]
  have e1 : ∀ i j, ∑ r' : Fin n → Fin k, ∑ a : Fin c → OA, ∑ b : Fin c → OB, ∑ m' : Fin d',
      (if r' = r then genLaw Pb pR π s (i, j, r', a, b, m') else 0) = π.wA i * π.wB j * pR r := by
    intro i j
    rw [Finset.sum_eq_single r]
    · simp only [if_true]
      rw [← ha i j r]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    · intro r' _ hr'; simp [hr']
    · simp
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hwA.2, hwB.2]
  ring

end GenIC

section Expand

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {n k c d d' : ℕ} {X : Type} [Fintype X] [DecidableEq X]

lemma margA_expand (E : X → Behavior IA IB OA OB) (q : X → ℝ) (P : Behavior IA IB OA OB)
    (hP : ∀ a b x y, P a b x y = ∑ e, q e * E e a b x y) (a : OA) (x : IA) :
    margA P a x = ∑ e, q e * margA (E e) a x := by
  unfold margA
  simp only [hP]
  have h1 : ∑ y : IB, ∑ b : OB, ∑ e, q e * E e a b x y = ∑ e, q e * ∑ y, ∑ b, E e a b x y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

lemma genLaw_expand (E : X → Behavior IA IB OA OB) (qb : Fin c → X → ℝ)
    (boxes : Fin c → Behavior IA IB OA OB)
    (hbox : ∀ l a b x y, boxes l a b x y = ∑ e, qb l e * E e a b x y)
    (pR : (Fin n → Fin k) → ℝ) (π : Protocol n k c d d' IA IB OA OB) (s : Fin n) (ω : GenΩ π) :
    genLaw boxes pR π s ω =
      ∑ lam : Fin c → X, (∏ l, qb l (lam l)) * genLaw (fun l => E (lam l)) pR π s ω := by
  unfold genLaw
  simp only [hbox]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [Finset.prod_mul_distrib]
  ring

lemma genAlice_expand (E : X → Behavior IA IB OA OB) (qb : Fin c → X → ℝ)
    (boxes : Fin c → Behavior IA IB OA OB)
    (hbox : ∀ l a b x y, boxes l a b x y = ∑ e, qb l e * E e a b x y)
    (pR : (Fin n → Fin k) → ℝ) (π : Protocol n k c d d' IA IB OA OB)
    (ω : Fin π.KA × (Fin n → Fin k) × (Fin c → OA) × Fin d') :
    genAliceLaw boxes pR π ω =
      ∑ lam : Fin c → X, (∏ l, qb l (lam l)) * genAliceLaw (fun l => E (lam l)) pR π ω := by
  unfold genAliceLaw
  simp only [margA_expand E _ _ (hbox _)]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [Finset.prod_mul_distrib]
  ring

lemma genAlice_sum {Pb : Fin c → Behavior IA IB OA OB} (hNS : ∀ j, IsNonSignaling (Pb j))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' IA IB OA OB) (hπ : π.IsValid) :
    ∑ ω, genAliceLaw Pb pR π ω = 1 := by
  obtain ⟨hwA, hwB, hA, -, hch0, hch1⟩ := hπ
  unfold genAliceLaw
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ i r (a : Fin c → OA), ∑ m' : Fin d', π.wA i * pR r *
      π.chan (π.enc r (π.recX i r a) a) m' *
      ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice i r) a l) =
      π.wA i * pR r * ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice i r) a l) := by
    intro i r a
    rw [← Finset.sum_mul, ← Finset.mul_sum, hch1, mul_one]
  simp only [h1]
  have h2 : ∀ i r, ∑ a : Fin c → OA, π.wA i * pR r *
      ∏ l, margA (Pb l) (a l) (Strategy.inputOf (π.alice i r) a l) = π.wA i * pR r := by
    intro i r
    rw [← Finset.mul_sum, box_sum_one hNS (hA i r), mul_one]
  simp only [h2, ← Finset.mul_sum, hpR.2, mul_one]
  exact hwA.2

lemma genAlice_fact {Pb : Fin c → Behavior IA IB OA OB}
    (pR : (Fin n → Fin k) → ℝ) (π : Protocol n k c d d' IA IB OA OB) (hπ : π.IsValid)
    (v : Fin d') (u : (Fin n → Fin k) × (Fin c → Fin c × IA) × (Fin c → OA)) :
    law (genAliceLaw Pb pR π) (fun ω => (ω.2.2.2, (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1)))
        (v, u) =
      law (genAliceLaw Pb pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1)) u *
        π.chan (π.enc u.1 u.2.1 u.2.2) v := by
  obtain ⟨-, -, -, -, -, hch1⟩ := hπ
  unfold law
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r _ =>
    Finset.sum_congr rfl (fun a _ => ?_)))
  by_cases hU : ((r, π.recX i r a, a) : (Fin n → Fin k) × (Fin c → Fin c × IA) × (Fin c → OA)) = u
  · subst hU
    simp only [Prod.mk.injEq, and_true, if_true]
    rw [Finset.sum_eq_single v]
    · simp only [if_true]
      unfold genAliceLaw
      simp only
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hch1]
      ring
    · intro m' _ hm'; simp [hm']
    · simp
  · have h1 : ∀ m' : Fin d', ¬ ((m', ((r, π.recX i r a, a) : (Fin n → Fin k) ×
        (Fin c → Fin c × IA) × (Fin c → OA))) = (v, u)) := by
      intro m' h; exact hU (Prod.mk.inj h).2
    simp only [h1, if_false, Finset.sum_const_zero, hU, zero_mul]

end Expand

section S32dec

abbrev DX := Option ((Fin 3 → Fin 2) × (Fin 3 → Fin 2))

noncomputable def Ext (e : DX) : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2) :=
  match e with
  | none => Pstar
  | some αβ => detBehavior αβ.1 αβ.2

lemma S32_dec (P : Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2)) (hP : P ∈ S32) :
    ∃ q : DX → ℝ, IsProbVec q ∧ ∀ a b x y, P a b x y = ∑ e, q e * Ext e a b x y := by
  have hsub : S32 ⊆ convexHull ℝ (Set.range Ext) := by
    unfold S32
    apply (convex_convexHull ℝ _).convexHull_subset_iff.mpr
    intro Q hQ
    rcases hQ with hQ | hQ
    · unfold LocalSet at hQ
      refine convexHull_mono ?_ hQ
      rintro _ ⟨αβ, rfl⟩
      exact ⟨some αβ, rfl⟩
    · rw [Set.mem_singleton_iff] at hQ
      subst hQ
      exact subset_convexHull ℝ _ ⟨none, rfl⟩
  have hP' := hsub hP
  rw [convexHull_range_eq_exists_affineCombination] at hP'
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hP'
  rw [Finset.affineCombination_eq_linear_combination s Ext w hw1] at hcomb
  refine ⟨fun e => if e ∈ s then w e else 0, ⟨fun e => ?_, ?_⟩, fun a b x y => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hw0 e h
    · exact le_refl 0
  · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw1
  · rw [← hcomb]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma sqrt3_bound : (1 : ℝ) / 5 ≤ 21 - 12 * Real.sqrt 3 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  nlinarith

end S32dec

section Final

variable {n k c d d' : ℕ}

lemma genLaw_nonneg' {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] {Pb : Fin c → Behavior IA IB OA OB} (hNS : ∀ l, IsNonSignaling (Pb l))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR) (π : Protocol n k c d d' IA IB OA OB)
    (hπ : π.IsValid) (s : Fin n) (ω : GenΩ π) : 0 ≤ genLaw Pb pR π s ω := by
  obtain ⟨hwA, hwB, -, -, hch0, -⟩ := hπ
  unfold genLaw
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hwA.1 _) (hwB.1 _)) (hpR.1 _))
    (hch0 _ _)) (Finset.prod_nonneg (fun l _ => (hNS l).1 _ _ _ _))

lemma genAlice_nonneg' {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] {Pb : Fin c → Behavior IA IB OA OB} (hNS : ∀ l, IsNonSignaling (Pb l))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR) (π : Protocol n k c d d' IA IB OA OB)
    (hπ : π.IsValid) (ω : Fin π.KA × (Fin n → Fin k) × (Fin c → OA) × Fin d') :
    0 ≤ genAliceLaw Pb pR π ω := by
  obtain ⟨hwA, hwB, -, -, hch0, -⟩ := hπ
  unfold genAliceLaw
  exact mul_nonneg (mul_nonneg (mul_nonneg (hwA.1 _) (hpR.1 _)) (hch0 _ _))
    (Finset.prod_nonneg (fun l _ => margA_nonneg' _ (hNS l) _ _))

end Final

end W58

open W58 in
theorem thm4_loc (c : ℕ) (boxes : Fin c → Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))
    (hboxes : ∀ i, boxes i ∈ S32) (n : ℕ) :
    SatisfiesIC n boxes ∧ SatisfiesIC_MG n boxes := by
  have hstar : ContractionCriterion Pstar := proposition_3.2 (1 / 5) (by norm_num) sqrt3_bound
  have hE_NS : ∀ e, IsNonSignaling (Ext e) := by
    intro e
    cases e with
    | none => exact hstar.1
    | some αβ => exact ns_det _ _
  have hE_G : ∀ e, GapProp (Ext e) := by
    intro e
    cases e with
    | none => exact gapProp_CC _ hstar
    | some αβ => exact gapProp_det _ _
  choose qb hqb using fun l => S32_dec (boxes l) (hboxes l)
  have hbox : ∀ l a b x y, boxes l a b x y = ∑ e, qb l e * Ext e a b x y := fun l => (hqb l).2
  have hqL : IsProbVec (fun lam : Fin c → DX => ∏ l, qb l (lam l)) := by
    refine ⟨fun lam => Finset.prod_nonneg (fun l _ => (hqb l).1.1 _), ?_⟩
    rw [← Fintype.prod_sum (fun l e => qb l e)]
    exact Finset.prod_eq_one (fun l _ => (hqb l).1.2)
  have main : ∀ (k d d' : ℕ) (pR : (Fin n → Fin k) → ℝ)
      (π : Protocol n k c d d' (Fin 3) (Fin 3) (Fin 2) (Fin 2)), IsProbVec pR → π.IsValid →
      genLHS boxes pR π ≤ genRHS boxes pR π ∧ genLHS_MG boxes pR π ≤ genRHS boxes pR π := by
    intro k d d' pR π hpR hπ
    have hlam := fun lam : Fin c → DX => ic_general_both (Pb := fun l => Ext (lam l))
      (fun l => hE_NS _) (fun l => hE_G _) pR hpR π hπ
    have hexp : ∀ s, genLaw boxes pR π s = fun ω =>
        ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genLaw (fun l => Ext (lam l)) pR π s ω :=
      fun s => funext (fun ω => genLaw_expand Ext qb boxes hbox pR π s ω)
    have hexpA : genAliceLaw boxes pR π = fun ω =>
        ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genAliceLaw (fun l => Ext (lam l)) pR π ω :=
      funext (fun ω => genAlice_expand Ext qb boxes hbox pR π ω)
    have hR : ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genRHS (fun l => Ext (lam l)) pR π ≤
        genRHS boxes pR π := by
      unfold genRHS
      rw [hexpA]
      exact mi_mix _ hqL (fun lam => genAliceLaw (fun l => Ext (lam l)) pR π)
        (fun lam ω => genAlice_nonneg' (fun l => hE_NS _) pR hpR π hπ ω)
        (fun lam => genAlice_sum (fun l => hE_NS _) pR hpR π hπ) _ _
        (fun v u => π.chan (π.enc u.1 u.2.1 u.2.2) v) (fun v u => hπ.2.2.2.2.1 _ _)
        (fun lam v u => by convert genAlice_fact (Pb := fun l => Ext (lam l)) pR π hπ v u)
    have hXZ : ∀ s (lam : Fin c → DX), law (genLaw (fun l => Ext (lam l)) pR π s)
        (fun ω => (ω.2.2.1 s, prefixOf ω.2.2.1 s)) =
        fun v => ∑ w, if (w s, prefixOf w s) = v then pR w else 0 := by
      intro s lam
      funext v
      have h := T2.law_comp (genLaw (fun l => Ext (lam l)) pR π s) (fun ω : GenΩ π => ω.2.2.1)
        (fun w => (w s, prefixOf w s)) v
      rw [genLaw_rmarg (fun l => hE_NS _) pR π hπ s] at h
      convert h using 1
    have hL : genLHS boxes pR π ≤
        ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genLHS (fun l => Ext (lam l)) pR π := by
      unfold genLHS
      simp only [hexp]
      calc _ ≤ ∑ s, ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) *
            cmi (genLaw (fun l => Ext (lam l)) pR π s) (fun ω => ω.2.2.1 s)
              (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun ω => prefixOf ω.2.2.1 s) :=
            Finset.sum_le_sum (fun s _ => cmi_mix _ hqL
              (fun lam => genLaw (fun l => Ext (lam l)) pR π s)
              (fun lam ω => genLaw_nonneg' (fun l => hE_NS _) pR hpR π hπ s ω) _ _ _ _
              (fun lam => hXZ s lam))
        _ = _ := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
    have hLM : genLHS_MG boxes pR π ≤
        ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genLHS_MG (fun l => Ext (lam l)) pR π := by
      unfold genLHS_MG
      simp only [hexp]
      calc _ ≤ ∑ s, ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) *
            cmi (genLaw (fun l => Ext (lam l)) pR π s) (fun ω => ω.2.2.1 s)
              (fun ω => (ω.2.2.2.2.2, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1))
              (fun ω => prefixOf ω.2.2.1 s) :=
            Finset.sum_le_sum (fun s _ => cmi_mix _ hqL
              (fun lam => genLaw (fun l => Ext (lam l)) pR π s)
              (fun lam ω => genLaw_nonneg' (fun l => hE_NS _) pR hpR π hπ s ω) _ _ _ _
              (fun lam => hXZ s lam))
        _ = _ := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
    constructor
    · calc genLHS boxes pR π ≤
            ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genLHS (fun l => Ext (lam l)) pR π := hL
        _ ≤ ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genRHS (fun l => Ext (lam l)) pR π :=
            Finset.sum_le_sum (fun lam _ => mul_le_mul_of_nonneg_left (hlam lam).1 (hqL.1 lam))
        _ ≤ genRHS boxes pR π := hR
    · calc genLHS_MG boxes pR π ≤
            ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genLHS_MG (fun l => Ext (lam l)) pR π := hLM
        _ ≤ ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genRHS (fun l => Ext (lam l)) pR π :=
            Finset.sum_le_sum (fun lam _ => mul_le_mul_of_nonneg_left (hlam lam).2 (hqL.1 lam))
        _ ≤ genRHS boxes pR π := hR
  exact ⟨fun k d d' pR π hpR hπ => (main k d d' pR π hpR hπ).1,
    fun k d d' pR π hpR hπ => (main k d d' pR π hpR hπ).2⟩


namespace W58
open T2

section D1tools

variable {Ω α β γ δ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

lemma mi_comm' (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : mi p X Y = mi p Y X := by
  unfold mi
  rw [ent_equiv p (fun ω => (X ω, Y ω)) (fun ω => (Y ω, X ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
  ring

lemma d1_step (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {m k : ℕ} (R : Ω → (Fin m → Fin k)) (Y : Ω → β)
    (s : Fin m) (h : 0 < s.val) :
    mi p (fun ω => R ω s) Y + cmi p (fun ω => R ω ⟨0, lt_trans h s.2⟩) (fun ω => R ω s) Y ≤
      mi p (fun ω => R ω s) (fun ω => prefixOf (R ω) s) +
        cmi p (fun ω => R ω s) Y (fun ω => prefixOf (R ω) s) := by
  have e1 : mi p (fun ω => R ω s) Y + cmi p (fun ω => R ω ⟨0, lt_trans h s.2⟩) (fun ω => R ω s) Y =
      mi p (fun ω => R ω s) (fun ω => (R ω ⟨0, lt_trans h s.2⟩, Y ω)) := by
    unfold mi cmi
    rw [ent_equiv p (fun ω => (R ω ⟨0, lt_trans h s.2⟩, R ω s, Y ω))
      (fun ω => (R ω s, (R ω ⟨0, lt_trans h s.2⟩, Y ω))) (by
        intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
    ring
  have e2 : mi p (fun ω => R ω s) (fun ω => prefixOf (R ω) s) +
      cmi p (fun ω => R ω s) Y (fun ω => prefixOf (R ω) s) =
      mi p (fun ω => R ω s) (fun ω => (prefixOf (R ω) s, Y ω)) := by
    unfold mi cmi
    rw [ent_equiv p (fun ω => (Y ω, prefixOf (R ω) s)) (fun ω => (prefixOf (R ω) s, Y ω)) (by
        intro ω ω'; simp only [Prod.mk.injEq]; tauto),
      ent_equiv p (fun ω => (R ω s, Y ω, prefixOf (R ω) s))
        (fun ω => (R ω s, (prefixOf (R ω) s, Y ω))) (by
        intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
    ring
  rw [e1, e2, mi_comm' p (fun ω => R ω s), mi_comm' p (fun ω => R ω s)]
  have e3 : mi p (fun ω => (R ω ⟨0, lt_trans h s.2⟩, Y ω)) (fun ω => R ω s) =
      mi p (fun ω => (fun z : (Fin m → Option (Fin k)) × β => (z.1 ⟨0, lt_trans h s.2⟩, z.2))
        (prefixOf (R ω) s, Y ω)) (fun ω => R ω s) := by
    apply mi_equivX'
    intro ω ω'
    have hp0 : ∀ ω, prefixOf (R ω) s ⟨0, lt_trans h s.2⟩ = some (R ω ⟨0, lt_trans h s.2⟩) := by
      intro ω
      unfold prefixOf
      rw [if_pos]
      exact h
    simp only [hp0, Prod.mk.injEq, Option.some.injEq]
  rw [e3]
  exact mi_mono p hp (fun ω => (prefixOf (R ω) s, Y ω)) (fun ω => R ω s)
    (fun z : (Fin m → Option (Fin k)) × β => (z.1 ⟨0, lt_trans h s.2⟩, z.2))

lemma d1_zero (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) {m k : ℕ} (R : Ω → (Fin m → Fin k)) (Y : Ω → β)
    (s : Fin m) (h : s.val = 0) :
    mi p (fun ω => R ω s) Y =
      mi p (fun ω => R ω s) (fun ω => prefixOf (R ω) s) +
        cmi p (fun ω => R ω s) Y (fun ω => prefixOf (R ω) s) := by
  have hpre : ∀ ω, prefixOf (R ω) s = fun _ => none := by
    intro ω; funext i; unfold prefixOf
    rw [if_neg]
    rw [Fin.lt_def, h]; omega
  have hc : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (X : Ω → Z),
      ent p (fun ω => (X ω, prefixOf (R ω) s)) = ent p X := by
    intro Z _ _ X
    apply ent_equiv
    intro ω ω'
    simp only [hpre, Prod.mk.injEq, and_true]
  have h0 : ent p (fun ω => prefixOf (R ω) s) = 0 := by
    rw [ent_equiv p (fun ω => prefixOf (R ω) s) (fun _ => ()) (by intro ω ω'; simp [hpre])]
    exact ent_unit p hp1
  have a1 : ent p (fun ω => (R ω s, prefixOf (R ω) s)) = ent p (fun ω => R ω s) := hc _ _
  have a2 : ent p (fun ω => (Y ω, prefixOf (R ω) s)) = ent p Y := hc _ _
  have a3 : ent p (fun ω => (R ω s, Y ω, prefixOf (R ω) s)) = ent p (fun ω => (R ω s, Y ω)) := by
    apply ent_equiv
    intro ω ω'
    simp only [hpre, Prod.mk.injEq, and_true]
  unfold mi cmi
  beta_reduce
  linarith [a1, a2, a3, h0]

lemma sum_law_eq (p : Ω → ℝ) (X : Ω → α) : ∑ a, law p X a = ∑ ω, p ω := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

end D1tools

section NSmix

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

lemma ns_of_mix {X : Type} [Fintype X] (E : X → Behavior IA IB OA OB)
    (hE : ∀ e, IsNonSignaling (E e)) (q : X → ℝ) (hq : IsProbVec q) (P : Behavior IA IB OA OB)
    (hP : ∀ a b x y, P a b x y = ∑ e, q e * E e a b x y) : IsNonSignaling P := by
  refine ⟨fun a b x y => ?_, fun x y => ?_, fun b x x' y => ?_, fun a x y y' => ?_⟩
  · rw [hP]; exact Finset.sum_nonneg (fun e _ => mul_nonneg (hq.1 e) ((hE e).1 _ _ _ _))
  · simp only [hP]
    have h1 : ∑ a : OA, ∑ b : OB, ∑ e, q e * E e a b x y = ∑ e, q e * ∑ a, ∑ b, E e a b x y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
      exact Finset.sum_comm
    rw [h1]
    simp only [(hE _).2.1, mul_one]
    exact hq.2
  · simp only [hP]
    have h1 : ∀ x, ∑ a : OA, ∑ e, q e * E e a b x y = ∑ e, q e * ∑ a, E e a b x y := by
      intro x; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    rw [h1, h1]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [(hE e).2.2.1 b x x' y]
  · simp only [hP]
    have h1 : ∀ y, ∑ b : OB, ∑ e, q e * E e a b x y = ∑ e, q e * ∑ b, E e a b x y := by
      intro y; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    rw [h1, h1]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [(hE e).2.2.2 a x y y']

end NSmix

section MarkovRHS

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {n k c d d' : ℕ}

lemma genRHS_eq_msgMI {Pb : Fin c → Behavior IA IB OA OB} (hNS : ∀ l, IsNonSignaling (Pb l))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR) (π : Protocol n k c d d' IA IB OA OB)
    (hπ : π.IsValid) : genRHS Pb pR π = msgMI Pb pR π := by
  have h0 : ∀ ω, 0 ≤ genAliceLaw Pb pR π ω := fun ω => genAlice_nonneg' hNS pR hpR π hπ ω
  unfold genRHS msgMI
  rw [mi_swap, mi_swap]
  congr 1
  exact condEnt_markov (genAliceLaw Pb pR π) h0 (fun ω => ω.2.2.2)
    (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1)) (fun u => π.enc u.1 u.2.1 u.2.2)
    (fun u => law (genAliceLaw Pb pR π) (fun ω => (ω.2.1, π.recX ω.1 ω.2.1 ω.2.2.1, ω.2.2.1)) u)
    (fun u => law_nonneg _ h0 _ _) (fun v m => π.chan m v)
    (fun v u => by convert genAlice_fact (Pb := Pb) pR π hπ v u)

end MarkovRHS

end W58

namespace W58I
open T2

section LogSum

variable {I : Type} [Fintype I]

lemma logsum (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, 0 < a i → 0 < b i) :
    (∑ i, a i) * Real.logb 2 ((∑ i, a i) / (∑ i, b i)) ≤ ∑ i, a i * Real.logb 2 (a i / b i) := by
  rcases (Finset.sum_nonneg (fun i _ => ha i) : (0 : ℝ) ≤ ∑ i, a i).eq_or_lt with h0 | hpos
  · have hz : ∀ i, a i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp h0.symm i (Finset.mem_univ i)
    simp [hz]
  · obtain ⟨i0, hi0⟩ : ∃ i, 0 < a i := by
      by_contra hne
      push_neg at hne
      have : ∑ i, a i ≤ 0 := Finset.sum_nonpos (fun i _ => hne i)
      linarith
    have hBpos : 0 < ∑ i, b i :=
      lt_of_lt_of_le (hs i0 hi0) (Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ i0))
    have hccpos : 0 < (∑ i, a i) / (∑ i, b i) := div_pos hpos hBpos
    have hg := gibbs a (fun i => (∑ i, a i) / (∑ i, b i) * b i) ha
      (fun i => mul_nonneg hccpos.le (hb i)) (fun i h => mul_pos hccpos (hs i h))
    have hsum : ∑ i, (∑ i, a i) / (∑ i, b i) * b i = ∑ i, a i := by
      rw [← Finset.mul_sum]
      field_simp
    rw [hsum, sub_self, zero_div] at hg
    have hterm : ∀ i, a i * Real.logb 2 ((∑ i, a i) / (∑ i, b i) * b i / a i) =
        a i * Real.logb 2 ((∑ i, a i) / (∑ i, b i)) - a i * Real.logb 2 (a i / b i) := by
      intro i
      rcases (ha i).eq_or_lt with h | h
      · rw [← h]; simp
      · have hbi := hs i h
        have h1 := h.ne'
        have h2 := hbi.ne'
        rw [show (∑ i, a i) / (∑ i, b i) * b i / a i = ((∑ i, a i) / (∑ i, b i)) / (a i / b i) by
          field_simp, Real.logb_div hccpos.ne' (div_pos h hbi).ne']
        ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.sum_mul] at hg
    linarith

end LogSum

section IredB

variable {R : Type} [Fintype R]

lemma condHull_prob {G : Type} [Fintype G] (p : R × G → ℝ) (hp : ∀ t, 0 ≤ p t) (v : R → ℝ)
    (hv : v ∈ condHull p) : (∀ r, 0 ≤ v r) ∧ ∑ r, v r = 1 := by
  have hconv : Convex ℝ {v : R → ℝ | (∀ r, 0 ≤ v r) ∧ ∑ r, v r = 1} := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun r => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 r)) (mul_nonneg hb (hy.1 r))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2]
      linarith
  have hsub : {v | ∃ g, 0 < margG p g ∧ v = condR p (margG p g) g} ⊆
      {v : R → ℝ | (∀ r, 0 ≤ v r) ∧ ∑ r, v r = 1} := by
    rintro v ⟨g, hg, rfl⟩
    refine ⟨fun r => div_nonneg (hp _) hg.le, ?_⟩
    unfold condR
    rw [← Finset.sum_div]
    exact div_self hg.ne'
  unfold condHull at hv
  exact convexHull_min hsub hconv hv

lemma kl_nonneg (q v : R → ℝ) (hq0 : ∀ r, 0 ≤ q r) (hq1 : ∑ r, q r = 1) (hv0 : ∀ r, 0 ≤ v r)
    (hv1 : ∑ r, v r = 1) (hs : ∀ r, 0 < q r → 0 < v r) : 0 ≤ klDiv q v := by
  have hg := gibbs q v hq0 hv0 hs
  rw [hv1, hq1, sub_self, zero_div] at hg
  unfold klDiv
  have : ∀ r, q r * Real.logb 2 (q r / v r) = -(q r * Real.logb 2 (v r / q r)) := by
    intro r
    rcases (hq0 r).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.logb_div h.ne' (hs r h).ne', Real.logb_div (hs r h).ne' h.ne']
      ring
  simp only [this, Finset.sum_neg_distrib]
  linarith

end IredB

section PerG

variable {R G1 G2 : Type} [Fintype R] [Fintype G1] [Fintype G2]

lemma per_g1 (w : R × (G1 × G2) → ℝ) (hw0 : ∀ t, 0 ≤ w t) (p1 : R × G1 → ℝ) (p2 : R × G2 → ℝ)
    (hp1 : ∀ r g1, p1 (r, g1) = ∑ g2, w (r, (g1, g2)))
    (hp2 : ∀ r g2, p2 (r, g2) = ∑ g1, w (r, (g1, g2))) (g1 : G1) :
    margG p1 g1 * sInf {D | ∃ v ∈ condHull p2,
        (∀ r, 0 < condR p1 (margG p1 g1) g1 r → 0 < v r) ∧
          D = klDiv (condR p1 (margG p1 g1) g1) v} ≤
      ∑ g2, (∑ r, w (r, (g1, g2))) * klDiv (fun r => w (r, (g1, g2)) / ∑ r', w (r', (g1, g2)))
        (fun r => (∑ g1', w (r, (g1', g2))) / ∑ r', ∑ g1', w (r', (g1', g2))) := by
  have hp20 : ∀ t, 0 ≤ p2 t := by
    rintro ⟨r, g2⟩; rw [hp2]; exact Finset.sum_nonneg (fun _ _ => hw0 _)
  have hm1' : margG p1 g1 = ∑ g2, ∑ r, w (r, (g1, g2)) := by
    unfold margG; simp only [hp1]; exact Finset.sum_comm
  have hc0 : ∀ g2, 0 ≤ ∑ r, w (r, (g1, g2)) := fun g2 => Finset.sum_nonneg (fun r _ => hw0 _)
  have hQ : ∀ g2 r, condR p2 (margG p2 g2) g2 r =
      (∑ g1', w (r, (g1', g2))) / ∑ r', ∑ g1', w (r', (g1', g2)) := by
    intro g2 r; unfold condR margG; simp only [hp2]
  rcases (show 0 ≤ margG p1 g1 by rw [hm1']; exact Finset.sum_nonneg (fun g2 _ => hc0 g2)).eq_or_lt
    with h0 | hpos
  · rw [← h0, zero_mul]
    have hz : ∀ g2, ∑ r, w (r, (g1, g2)) = 0 := fun g2 =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun g2 _ => hc0 g2)).mp (by rw [← hm1', ← h0]) g2
        (Finset.mem_univ g2)
    simp [hz]
  · set m1 := margG p1 g1 with hm1
    let v : R → ℝ := fun r => ∑ g2, ((∑ r', w (r', (g1, g2))) / m1) * condR p2 (margG p2 g2) g2 r
    have hvmem : v ∈ condHull p2 := by
      unfold condHull
      have hve : v = ∑ g2 ∈ Finset.univ.filter (fun g2 => 0 < ∑ r', w (r', (g1, g2))),
          ((∑ r', w (r', (g1, g2))) / m1) • condR p2 (margG p2 g2) g2 := by
        funext r
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun g2 _ => ?_)
        split_ifs with h
        · rfl
        · have : ∑ r', w (r', (g1, g2)) = 0 := le_antisymm (not_lt.mp h) (hc0 g2)
          rw [this, zero_div, zero_mul]
      rw [hve]
      apply (convex_convexHull ℝ _).sum_mem
      · intro g2 _; exact div_nonneg (hc0 g2) hpos.le
      · rw [← Finset.sum_div, Finset.sum_filter]
        have : ∑ g2, (if 0 < ∑ r', w (r', (g1, g2)) then ∑ r', w (r', (g1, g2)) else 0) = m1 := by
          calc (∑ g2, if 0 < ∑ r', w (r', (g1, g2)) then ∑ r', w (r', (g1, g2)) else 0)
              = ∑ g2, ∑ r, w (r, (g1, g2)) := Finset.sum_congr rfl (fun g2 _ => by
                split_ifs with h
                · rfl
                · exact (le_antisymm (not_lt.mp h) (hc0 g2)).symm)
            _ = m1 := hm1'.symm
        rw [this, div_self hpos.ne']
      · intro g2 hg2
        rw [Finset.mem_filter] at hg2
        apply subset_convexHull
        refine ⟨g2, ?_, rfl⟩
        unfold margG
        simp only [hp2]
        rw [Finset.sum_comm]
        exact lt_of_lt_of_le hg2.2 (Finset.single_le_sum (f := fun g1' => ∑ r, w (r, (g1', g2)))
          (fun g1' _ => Finset.sum_nonneg (fun r _ => hw0 _)) (Finset.mem_univ g1))
    have hQpos : ∀ r g2, 0 < w (r, (g1, g2)) → 0 < condR p2 (margG p2 g2) g2 r := by
      intro r g2 h
      rw [hQ]
      have h1 : 0 < ∑ g1', w (r, (g1', g2)) :=
        lt_of_lt_of_le h (Finset.single_le_sum (f := fun g1' => w (r, (g1', g2)))
          (fun g1' _ => hw0 _) (Finset.mem_univ g1))
      have h2 : 0 < ∑ r', ∑ g1', w (r', (g1', g2)) :=
        lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun r' => ∑ g1', w (r', (g1', g2)))
          (fun r' _ => Finset.sum_nonneg (fun g1' _ => hw0 _)) (Finset.mem_univ r))
      exact div_pos h1 h2
    have hQ0 : ∀ g2 r, 0 ≤ condR p2 (margG p2 g2) g2 r := fun g2 r => by
      rw [hQ]
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => hw0 _))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hw0 _)))
    have hsupp : ∀ r, 0 < condR p1 m1 g1 r → 0 < v r := by
      intro r hr
      unfold condR at hr
      have hp1pos : 0 < p1 (r, g1) := by
        by_contra hne
        push_neg at hne
        have : p1 (r, g1) / m1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hne hpos.le
        linarith
      rw [hp1] at hp1pos
      obtain ⟨g2, hg2⟩ : ∃ g2, 0 < w (r, (g1, g2)) := by
        by_contra hne
        push_neg at hne
        have := Finset.sum_nonpos (fun g2 (_ : g2 ∈ Finset.univ) => hne g2)
        linarith
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun g2 => ((∑ r', w (r', (g1, g2))) / m1) * condR p2 (margG p2 g2) g2 r)
        (fun g2 _ => mul_nonneg (div_nonneg (hc0 g2) hpos.le) (hQ0 g2 r)) (Finset.mem_univ g2))
      apply mul_pos
      · apply div_pos _ hpos
        exact lt_of_lt_of_le hg2 (Finset.single_le_sum (f := fun r' => w (r', (g1, g2)))
          (fun r' _ => hw0 _) (Finset.mem_univ r))
      · exact hQpos r g2 hg2
    have hq0 : ∀ r, 0 ≤ condR p1 m1 g1 r := fun r => by
      unfold condR
      rw [hp1]
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => hw0 _)) hpos.le
    have hq1 : ∑ r, condR p1 m1 g1 r = 1 := by
      unfold condR
      rw [← Finset.sum_div]
      exact div_self hpos.ne'
    have hbdd : BddBelow {D | ∃ v ∈ condHull p2, (∀ r, 0 < condR p1 m1 g1 r → 0 < v r) ∧
        D = klDiv (condR p1 m1 g1) v} := by
      refine ⟨0, ?_⟩
      rintro D ⟨v', hv', hs', rfl⟩
      obtain ⟨h0', h1'⟩ := condHull_prob p2 hp20 v' hv'
      exact kl_nonneg _ _ hq0 hq1 h0' h1' hs'
    have hinf : sInf {D | ∃ v ∈ condHull p2, (∀ r, 0 < condR p1 m1 g1 r → 0 < v r) ∧
        D = klDiv (condR p1 m1 g1) v} ≤ klDiv (condR p1 m1 g1) v :=
      csInf_le hbdd ⟨v, hvmem, hsupp, rfl⟩
    refine le_trans (mul_le_mul_of_nonneg_left hinf hpos.le) ?_
    -- the log-sum step
    have hA : ∀ r, p1 (r, g1) = ∑ g2, w (r, (g1, g2)) := fun r => hp1 r g1
    have hB : ∀ r, m1 * v r = ∑ g2, (∑ r', w (r', (g1, g2))) * condR p2 (margG p2 g2) g2 r := by
      intro r
      simp only [v]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g2 _ => ?_)
      field_simp
    have hL : m1 * klDiv (condR p1 m1 g1) v = ∑ r, (∑ g2, w (r, (g1, g2))) *
        Real.logb 2 ((∑ g2, w (r, (g1, g2))) /
          (∑ g2, (∑ r', w (r', (g1, g2))) * condR p2 (margG p2 g2) g2 r)) := by
      unfold klDiv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← hA r, ← hB r]
      unfold condR
      have e : m1 * (p1 (r, g1) / m1) = p1 (r, g1) := by field_simp
      rw [div_div, ← mul_assoc, e]
    have hRt : ∀ g2, (∑ r, w (r, (g1, g2))) *
        klDiv (fun r => w (r, (g1, g2)) / ∑ r', w (r', (g1, g2)))
          (fun r => (∑ g1', w (r, (g1', g2))) / ∑ r', ∑ g1', w (r', (g1', g2))) =
        ∑ r, w (r, (g1, g2)) * Real.logb 2 (w (r, (g1, g2)) /
          ((∑ r', w (r', (g1, g2))) * condR p2 (margG p2 g2) g2 r)) := by
      intro g2
      unfold klDiv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hQ g2 r]
      rcases (hc0 g2).eq_or_lt with hc | hc
      · have hwz : w (r, (g1, g2)) = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => hw0 (r', (g1, g2)))).mp hc.symm r
            (Finset.mem_univ r)
          exact this
        rw [← hc, hwz]; simp
      · rw [div_div]
        field_simp
    rw [hL, Finset.sum_congr rfl (fun g2 _ => hRt g2), Finset.sum_comm]
    apply Finset.sum_le_sum
    intro r _
    exact logsum (fun g2 => w (r, (g1, g2)))
      (fun g2 => (∑ r', w (r', (g1, g2))) * condR p2 (margG p2 g2) g2 r)
      (fun g2 => hw0 _) (fun g2 => mul_nonneg (hc0 g2) (hQ0 g2 r))
      (fun g2 h => mul_pos (lt_of_lt_of_le h (Finset.single_le_sum
        (f := fun r' => w (r', (g1, g2))) (fun r' _ => hw0 _) (Finset.mem_univ r)))
        (hQpos r g2 h))

end PerG

section IpiMain

variable {Ω R G1 G2 : Type} [Fintype Ω] [Fintype R] [Fintype G1] [Fintype G2]

lemma law_id' {α : Type} [Fintype α] (p : α → ℝ) : law p (fun t => t) = p := by
  funext a; unfold law; simp

lemma mi_law (Q : Ω → ℝ) (X : Ω → R) (Y : Ω → G1) :
    mi (law Q (fun ω => (X ω, Y ω))) (fun t => t.1) (fun t => t.2) = mi Q X Y := by
  have hc : ∀ {δ : Type} [Fintype δ] [DecidableEq δ] (F : R × G1 → δ),
      law (law Q (fun ω => (X ω, Y ω))) F = law Q (fun ω => F (X ω, Y ω)) := by
    intro δ _ _ F
    funext d
    rw [law_comp Q (fun ω => (X ω, Y ω)) F d]
    rfl
  unfold mi ent
  beta_reduce
  rw [hc (fun t => t.1), hc (fun t => t.2), hc (fun t => (t.1, t.2))]

lemma law_marg1 (Q : Ω → ℝ) (X : Ω → R) (Y1 : Ω → G1) (Y2 : Ω → G2) (r : R) (g1 : G1) :
    law Q (fun ω => (X ω, Y1 ω)) (r, g1) =
      ∑ g2, law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r, (g1, g2)) := by
  have h := law_comp Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (fun t => (t.1, t.2.1)) (r, g1)
  simp only at h
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single g1]
    · simp
    · intro g1' _ hg; simp [hg]
    · simp
  · intro r' _ hr; simp [hr]
  · simp

lemma law_marg2 (Q : Ω → ℝ) (X : Ω → R) (Y1 : Ω → G1) (Y2 : Ω → G2) (r : R) (g2 : G2) :
    law Q (fun ω => (X ω, Y2 ω)) (r, g2) =
      ∑ g1, law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r, (g1, g2)) := by
  have h := law_comp Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (fun t => (t.1, t.2.2)) (r, g2)
  simp only at h
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun g1 _ => ?_)
    rw [Finset.sum_eq_single g2]
    · simp
    · intro g2' _ hg; simp [hg]
    · simp
  · intro r' _ hr; simp [hr]
  · simp

lemma ipi_bound (Q : Ω → ℝ) (hQ : IsProbVec Q) (X : Ω → R) (Y1 : Ω → G1) (Y2 : Ω → G2) :
    mi Q X Y1 + mi Q X Y2 - mi Q X (fun ω => (Y1 ω, Y2 ω)) ≤
      Ipi (law Q (fun ω => (X ω, Y1 ω))) (law Q (fun ω => (X ω, Y2 ω))) := by
  have hw0 : ∀ t, 0 ≤ law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) t := fun t => law_nonneg Q hQ.1 _ t
  have key := Finset.sum_le_sum (fun g1 (_ : g1 ∈ Finset.univ) =>
    per_g1 _ hw0 _ _ (law_marg1 Q X Y1 Y2) (law_marg2 Q X Y1 Y2) g1)
  have hc2 : cmi Q X Y1 Y2 = ∑ g1, ∑ g2,
      (∑ r, law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r, (g1, g2))) *
        klDiv (fun r => law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r, (g1, g2)) /
          ∑ r', law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r', (g1, g2)))
        (fun r => (∑ g1', law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r, (g1', g2))) /
          ∑ r', ∑ g1', law Q (fun ω => (X ω, (Y1 ω, Y2 ω))) (r', (g1', g2))) := by
    rw [cmi_gap Q hQ.1 X Y1 Y2, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun g2 _ => gap_kl _ (fun g1 r => hw0 _))
  have hchain : cmi Q X Y1 Y2 = mi Q X (fun ω => (Y1 ω, Y2 ω)) - mi Q X Y2 := by
    unfold cmi mi; ring
  unfold Ipi
  rw [mi_law]
  linarith

lemma ired_bound (Q : Ω → ℝ) (hQ : IsProbVec Q) (X : Ω → R) (Y1 : Ω → G1) (Y2 : Ω → G2) :
    mi Q X Y1 + mi Q X Y2 -
        Ired (law Q (fun ω => (X ω, Y1 ω))) (law Q (fun ω => (X ω, Y2 ω))) ≤
      mi Q X (fun ω => (Y1 ω, Y2 ω)) := by
  have h1 := ipi_bound Q hQ X Y1 Y2
  have h2 := ipi_bound Q hQ X Y2 Y1
  have hsym : mi Q X (fun ω => (Y2 ω, Y1 ω)) = mi Q X (fun ω => (Y1 ω, Y2 ω)) := by
    unfold mi
    rw [ent_equiv Q (fun ω => (Y2 ω, Y1 ω)) (fun ω => (Y1 ω, Y2 ω)) (by
        intro ω ω'; simp only [Prod.mk.injEq]; tauto),
      ent_equiv Q (fun ω => (X ω, (Y2 ω, Y1 ω))) (fun ω => (X ω, (Y1 ω, Y2 ω))) (by
        intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
  rw [hsym] at h2
  have hmin := le_min h1 (show mi Q X Y1 + mi Q X Y2 - mi Q X (fun ω => (Y1 ω, Y2 ω)) ≤
      Ipi (law Q (fun ω => (X ω, Y2 ω))) (law Q (fun ω => (X ω, Y1 ω))) by linarith)
  unfold Ired
  linarith

end IpiMain

end W58I


namespace W58
open T2

section Joint

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
variable {n k c d d' : ℕ}

theorem joint_gen {Pb : Fin c → Behavior IA IB OA OB} (hNS : ∀ j, IsNonSignaling (Pb j))
    (hG : ∀ j, GapProp (Pb j)) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' IA IB OA OB) (hπ : π.IsValid) (s s' : Fin n) :
    ∃ Q : (Fin π.KA × (Fin n → Fin k)) × (Fin π.KB × Fin d') × (Fin c → IB → OB) → ℝ,
      IsProbVec Q ∧
      law Q (fun t => (t.1.2, π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2))) =
        law (genLaw Pb pR π s) (fun ω => (ω.2.2.1, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) ∧
      law Q (fun t => (t.1.2, π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) =
        law (genLaw Pb pR π s') (fun ω => (ω.2.2.1, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) ∧
      mi Q (fun t => t.1.2)
        (fun t => (π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2),
          π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) ≤
        genRHS Pb pR π := by
  have hπ' := hπ
  obtain ⟨hwA, hwB, hA, hB, hch0, hch1⟩ := hπ
  have hpρ : IsProbVec (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2) := by
    refine ⟨fun t => mul_nonneg (hwA.1 _) (hpR.1 _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hpR.2, mul_one]
    exact hwA.2
  have hch0' : ∀ (t : Fin π.KA × (Fin n → Fin k)) (a : Fin c → OA) (z : Fin π.KB × Fin d'),
      0 ≤ π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2 :=
    fun t a z => mul_nonneg (hwB.1 _) (hch0 _ _)
  have hch1' : ∀ (t : Fin π.KA × (Fin n → Fin k)) (a : Fin c → OA),
      ∑ z : Fin π.KB × Fin d', π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2 = 1 := by
    intro t a
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hch1, mul_one]
    exact hwB.2
  obtain ⟨Q, hQ, -, hQ3, hQ4⟩ := GL3 (IB := IB) (OB := OB) hNS hG _ hpρ
    (fun t => π.alice t.1 t.2) (fun t => hA t.1 t.2) _ hch0' hch1'
  have hpq : ∀ (u : Fin n) (ω : GenΩ π),
      BLaw Pb (fun t : Fin π.KA × (Fin n → Fin k) => π.wA t.1 * pR t.2)
        (fun t => π.alice t.1 t.2)
        (fun t a (z : Fin π.KB × Fin d') => π.wB z.1 * π.chan (π.enc t.2 (π.recX t.1 t.2 a) a) z.2)
        (fun z => π.bob z.1 u z.2) (eG π ω) = genLaw Pb pR π u ω := by
    intro u ω
    obtain ⟨i, j, r, a, b, m⟩ := ω
    simp only [eG, Equiv.coe_fn_mk, BLaw, genLaw]
    ring
  have hlaw : ∀ u : Fin n,
      law Q (fun t => (t.1.2, π.guess t.2.1.1 u t.2.1.2 (bo (π.bob t.2.1.1 u t.2.1.2) t.2.2))) =
        law (genLaw Pb pR π u) (fun ω => (ω.2.2.1, π.guess ω.2.1 u ω.2.2.2.2.2 ω.2.2.2.2.1)) := by
    intro u
    have h1 := law_push Q _ (fun m ξ => bo (π.bob m.1 u m.2) ξ)
      (hQ4 (fun z => π.bob z.1 u z.2) (fun z => hB z.1 u z.2))
      (fun (r : Fin π.KA × (Fin n → Fin k)) (m : Fin π.KB × Fin d') (b : Fin c → OB) =>
        (r.2, π.guess m.1 u m.2 b))
    rw [h1]
    exact (law_transport (eG π) (genLaw Pb pR π u) _ (hpq u)
      (fun ω => (ω.2.2.1, π.guess ω.2.1 u ω.2.2.2.2.2 ω.2.2.2.2.1))
      (fun ω => (ω.1.2, π.guess ω.2.2.2.1 u ω.2.2.2.2 ω.2.2.1)) (fun ω => rfl)).symm
  refine ⟨Q, hQ, hlaw s, hlaw s', ?_⟩
  rw [← rhs_gen hNS pR hpR π hπ']
  refine le_trans ?_ hQ3
  have m1 : mi Q (fun t => t.1.2)
      (fun t => (π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2),
        π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) ≤
      mi Q (fun t => t.1.2) (fun t => t.2) := by
    rw [mi_comm' Q (fun t => t.1.2), mi_comm' Q (fun t => t.1.2)]
    exact mi_mono Q hQ.1 (fun t => t.2) (fun t => t.1.2)
      (fun z => (π.guess z.1.1 s z.1.2 (bo (π.bob z.1.1 s z.1.2) z.2),
        π.guess z.1.1 s' z.1.2 (bo (π.bob z.1.1 s' z.1.2) z.2)))
  exact le_trans m1 (mi_mono Q hQ.1 (fun t => t.1) (fun t => t.2) (fun r => r.2))

end Joint

end W58

namespace W58
open T2

section MixConv

variable {Λ Ω α β : Type} [Fintype Λ] [Fintype Ω] [Fintype α] [Fintype β]
  {dα : DecidableEq α} {dβ : DecidableEq β}

lemma mi_eq_cmi_unit (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (X : Ω → α) (Y : Ω → β) :
    mi p X Y = cmi p X Y (fun _ => ()) := by
  unfold mi cmi
  rw [ent_equiv p (fun ω => (X ω, ())) X (by intro ω ω'; simp),
    ent_equiv p (fun ω => (Y ω, ())) Y (by intro ω ω'; simp),
    ent_equiv p (fun ω => (X ω, Y ω, ())) (fun ω => (X ω, Y ω)) (by intro ω ω'; simp),
    ent_unit p hp1]
  ring

lemma mi_mix_conv (q : Λ → ℝ) (hq : IsProbVec q) (p : Λ → Ω → ℝ) (hp0 : ∀ l ω, 0 ≤ p l ω)
    (hp1 : ∀ l, ∑ ω, p l ω = 1) (X : Ω → α) (Y : Ω → β) (L : α → ℝ)
    (hX : ∀ l, law (p l) X = L) :
    mi (fun ω => ∑ l, q l * p l ω) X Y ≤ ∑ l, q l * mi (p l) X Y := by
  have hm1 : ∑ ω, ∑ l, q l * p l ω = 1 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hp1, mul_one]
    exact hq.2
  rw [mi_eq_cmi_unit _ hm1]
  simp only [mi_eq_cmi_unit _ (hp1 _)]
  refine cmi_mix q hq p hp0 X Y (fun _ => ()) (fun v => L v.1) (fun l => ?_)
  funext v
  obtain ⟨x, u⟩ := v
  rw [← hX l]
  unfold law
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

lemma mi_eq_of_law {Ω' : Type} [Fintype Ω'] (p : Ω → ℝ) (q : Ω' → ℝ) (X : Ω → α) (Y : Ω → β)
    (X' : Ω' → α) (Y' : Ω' → β)
    (h : law p (fun ω => (X ω, Y ω)) = law q (fun ω => (X' ω, Y' ω))) :
    mi p X Y = mi q X' Y' := by
  have e1 := ent_of_law p q (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) h (fun w => w.1)
  have e2 := ent_of_law p q (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) h (fun w => w.2)
  have e3 := ent_of_law p q (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) h (fun w => w)
  unfold mi
  exact by
    have : ent p X = ent q X' := e1
    have : ent p Y = ent q Y' := e2
    have : ent p (fun ω => (X ω, Y ω)) = ent q (fun ω => (X' ω, Y' ω)) := e3
    linarith

end MixConv

end W58

open W58 W58I in
theorem solution (c : ℕ) (boxes : Fin c → Behavior (Fin 3) (Fin 3) (Fin 2) (Fin 2))
    (hboxes : ∀ i, boxes i ∈ S32) (n k d d' : ℕ) (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : Protocol n k c d d' (Fin 3) (Fin 3) (Fin 2) (Fin 2)) (hπ : π.IsValid) (s s' : Fin n) :
    mi (genLaw boxes pR π s) (fun ω => ω.2.2.1)
        (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) +
      mi (genLaw boxes pR π s') (fun ω => ω.2.2.1)
        (fun ω => π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1) -
      Ired (law (genLaw boxes pR π s) fun ω => (ω.2.2.1, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1))
        (law (genLaw boxes pR π s') fun ω => (ω.2.2.1, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) ≤
    msgMI boxes pR π := by
  have hstar : ContractionCriterion Pstar := proposition_3.2 (1 / 5) (by norm_num) sqrt3_bound
  have hE_NS : ∀ e, IsNonSignaling (Ext e) := by
    intro e
    cases e with
    | none => exact hstar.1
    | some αβ => exact ns_det _ _
  have hE_G : ∀ e, GapProp (Ext e) := by
    intro e
    cases e with
    | none => exact gapProp_CC _ hstar
    | some αβ => exact gapProp_det _ _
  choose qb hqb using fun l => S32_dec (boxes l) (hboxes l)
  have hbox : ∀ l a b x y, boxes l a b x y = ∑ e, qb l e * Ext e a b x y := fun l => (hqb l).2
  have hNSb : ∀ l, IsNonSignaling (boxes l) := fun l =>
    ns_of_mix Ext hE_NS (qb l) (hqb l).1 (boxes l) (hqb l).2
  have hqL : IsProbVec (fun lam : Fin c → DX => ∏ l, qb l (lam l)) := by
    refine ⟨fun lam => Finset.prod_nonneg (fun l _ => (hqb l).1.1 _), ?_⟩
    rw [← Fintype.prod_sum (fun l e => qb l e)]
    exact Finset.prod_eq_one (fun l _ => (hqb l).1.2)
  choose Qf hQf using fun lam : Fin c → DX => joint_gen (Pb := fun l => Ext (lam l))
    (fun l => hE_NS _) (fun l => hE_G _) pR hpR π hπ s s'
  have hQf' : ∀ lam : Fin c → DX, (∀ t, 0 ≤ Qf lam t) ∧ (∑ t, Qf lam t = 1) ∧
      law (Qf lam) (fun t => (t.1.2, π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2))) =
        law (genLaw (fun l => Ext (lam l)) pR π s)
          (fun ω => (ω.2.2.1, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) ∧
      law (Qf lam) (fun t => (t.1.2, π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) =
        law (genLaw (fun l => Ext (lam l)) pR π s')
          (fun ω => (ω.2.2.1, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) ∧
      mi (Qf lam) (fun t => t.1.2)
        (fun t => (π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2),
          π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) ≤
        genRHS (fun l => Ext (lam l)) pR π := by
    intro lam
    obtain ⟨⟨h0, h1⟩, h2, h3, h4⟩ := hQf lam
    exact ⟨h0, by convert h1, by convert h2, by convert h3, by convert h4⟩
  have hexp : ∀ u, genLaw boxes pR π u = fun ω =>
      ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genLaw (fun l => Ext (lam l)) pR π u ω :=
    fun u => funext (fun ω => genLaw_expand Ext qb boxes hbox pR π u ω)
  have hexpA : genAliceLaw boxes pR π = fun ω =>
      ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genAliceLaw (fun l => Ext (lam l)) pR π ω :=
    funext (fun ω => genAlice_expand Ext qb boxes hbox pR π ω)
  have hQm : IsProbVec (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t) := by
    refine ⟨fun t => Finset.sum_nonneg (fun lam _ => mul_nonneg (hqL.1 lam) ((hQf' lam).1 t)), ?_⟩
    rw [Finset.sum_comm]
    have hs : ∀ lam : Fin c → DX, ∑ t, Qf lam t = 1 := fun lam => (hQf' lam).2.1
    simp only [← Finset.mul_sum, hs, mul_one]
    exact hqL.2
  have hL1 : law (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t)
      (fun t => (t.1.2, π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2))) =
      law (genLaw boxes pR π s) (fun ω => (ω.2.2.1, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) := by
    funext v
    rw [law_mix, hexp s, law_mix]
    refine Finset.sum_congr rfl (fun lam _ => ?_)
    rw [(hQf' lam).2.2.1]
  have hL2 : law (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t)
      (fun t => (t.1.2, π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) =
      law (genLaw boxes pR π s') (fun ω => (ω.2.2.1, π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1)) := by
    funext v
    rw [law_mix, hexp s', law_mix]
    refine Finset.sum_congr rfl (fun lam _ => ?_)
    rw [(hQf' lam).2.2.2.1]
  have hRm : ∀ lam : Fin c → DX, law (Qf lam) (fun t => t.1.2) = pR := by
    intro lam
    funext r
    have h1 := T2.law_comp (Qf lam)
      (fun t => (t.1.2, π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2)))
      (fun w => w.1) r
    have h2 := T2.law_comp (genLaw (fun l => Ext (lam l)) pR π s)
      (fun ω => (ω.2.2.1, π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1)) (fun w => w.1) r
    rw [(hQf' lam).2.2.1] at h1
    have h3 : law (Qf lam) (fun t => t.1.2) r =
        law (genLaw (fun l => Ext (lam l)) pR π s) (fun ω => ω.2.2.1) r := by
      simp only at h1 h2
      rw [h1, h2]
    rw [h3, genLaw_rmarg (fun l => hE_NS _) pR π hπ s]
  have hmiQ := mi_mix_conv (dβ := inferInstance) _ hqL Qf (fun lam t => (hQf' lam).1 t) (fun lam => (hQf' lam).2.1)
    (fun t => t.1.2)
    (fun t => (π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2),
      π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) pR hRm
  have hR : ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genRHS (fun l => Ext (lam l)) pR π ≤
      genRHS boxes pR π := by
    unfold genRHS
    rw [hexpA]
    exact mi_mix _ hqL (fun lam => genAliceLaw (fun l => Ext (lam l)) pR π)
      (fun lam ω => genAlice_nonneg' (fun l => hE_NS _) pR hpR π hπ ω)
      (fun lam => genAlice_sum (fun l => hE_NS _) pR hpR π hπ) _ _
      (fun v u => π.chan (π.enc u.1 u.2.1 u.2.2) v) (fun v u => hπ.2.2.2.2.1 _ _)
      (fun lam v u => by convert genAlice_fact (Pb := fun l => Ext (lam l)) pR π hπ v u)
  have hstep : ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * mi (Qf lam) (fun t => t.1.2)
      (fun t => (π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2),
        π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) ≤
      ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * genRHS (fun l => Ext (lam l)) pR π :=
    Finset.sum_le_sum (fun lam _ => mul_le_mul_of_nonneg_left (hQf' lam).2.2.2.2 (hqL.1 lam))
  have hmsg := genRHS_eq_msgMI hNSb pR hpR π hπ
  have hI : mi (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t) (fun t => t.1.2)
        (fun t => π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2)) +
      mi (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t) (fun t => t.1.2)
        (fun t => π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2)) -
      Ired (law (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t)
          (fun t => (t.1.2, π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2))))
        (law (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t)
          (fun t => (t.1.2, π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2)))) ≤
      mi (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t) (fun t => t.1.2)
        (fun t => (π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2),
          π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))) := by
    convert ired_bound _ hQm (fun t => t.1.2)
      (fun t => π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2))
      (fun t => π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2))
  have e1 := mi_eq_of_law (genLaw boxes pR π s)
    (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t) (fun ω => ω.2.2.1)
    (fun ω => π.guess ω.2.1 s ω.2.2.2.2.2 ω.2.2.2.2.1) (fun t => t.1.2)
    (fun t => π.guess t.2.1.1 s t.2.1.2 (bo (π.bob t.2.1.1 s t.2.1.2) t.2.2)) hL1.symm
  have e2 := mi_eq_of_law (genLaw boxes pR π s')
    (fun t => ∑ lam : Fin c → DX, (∏ l, qb l (lam l)) * Qf lam t) (fun ω => ω.2.2.1)
    (fun ω => π.guess ω.2.1 s' ω.2.2.2.2.2 ω.2.2.2.2.1) (fun t => t.1.2)
    (fun t => π.guess t.2.1.1 s' t.2.1.2 (bo (π.bob t.2.1.1 s' t.2.1.2) t.2.2)) hL2.symm
  rw [e1, e2, ← hL1, ← hL2, ← hmsg]
  linarith
