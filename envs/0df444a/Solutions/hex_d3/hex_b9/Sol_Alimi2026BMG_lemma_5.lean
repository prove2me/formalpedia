-- Prove2me | solution 1 for Alimi2026BMG.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:03:40.222924+00:00
-- url     : https://prove2.me/submissions/6731d781-8d98-42bc-ae1e-6706afc929c3

import Definitions.hex_bd.hex_85.Def_Alimi2026BMG_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Alimi2026BMG

open Finset

section Basic

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

omit [DecidableEq A] in
theorem util_eq_of_home (G : BMG A L) (s : A → L) (a : A) (h : s a = G.home) :
    util G s a = -G.p a G.home := by
  simp [util, h]

omit [DecidableEq A] in
theorem util_eq_baker (G : BMG A L) (s : A → L) (a : A) (h : s a ≠ G.home)
    (hb : G.isBaker a = true) :
    util G s a = (nM G s (s a) : ℝ) / (nB G s (s a) : ℝ) - G.p a (s a) := by
  simp [util, h, hb]

omit [DecidableEq A] in
theorem util_eq_miller (G : BMG A L) (s : A → L) (a : A) (h : s a ≠ G.home)
    (hb : G.isBaker a = false) :
    util G s a = (nB G s (s a) : ℝ) / (nM G s (s a) : ℝ) - G.p a (s a) := by
  simp [util, h, hb]

theorem util_update_home (G : BMG A L) (hG : ValidCosts G) (s : A → L) (a : A) :
    util G (Function.update s a G.home) a = 0 := by
  rw [util_eq_of_home G _ a (by simp), hG.2 a, neg_zero]

/-- In a PNE every agent has non-negative utility (it could always go home). -/
theorem util_nonneg_of_pne (G : BMG A L) (hG : ValidCosts G) (s : A → L) (hs : IsPNE G s)
    (a : A) : 0 ≤ util G s a := by
  have := hs a G.home
  rwa [util_update_home G hG] at this

omit [DecidableEq A] in
/-- Sum over agents of one type away from home of the opposite-type to own-type ratio at their
location is at most the number of opposite-type agents away from home. -/
theorem ratio_sum_le (P Q : A → Prop) [DecidablePred P] [DecidablePred Q] (f : A → L) (h : L) :
    ∑ a ∈ univ.filter (fun a => P a ∧ f a ≠ h),
      ((univ.filter (fun b => Q b ∧ f b = f a)).card : ℝ) /
        ((univ.filter (fun b => P b ∧ f b = f a)).card : ℝ) ≤
      ((univ.filter (fun b => Q b ∧ f b ≠ h)).card : ℝ) := by
  set S := univ.filter (fun a => P a ∧ f a ≠ h) with hS
  set t := S.image f with ht
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := t) (g := f)
    (fun i hi => Finset.mem_image_of_mem f hi)]
  have hin : ∀ l ∈ t, ∑ a ∈ S with f a = l,
      ((univ.filter (fun b => Q b ∧ f b = f a)).card : ℝ) /
        ((univ.filter (fun b => P b ∧ f b = f a)).card : ℝ) =
      ((univ.filter (fun b => Q b ∧ f b = l)).card : ℝ) := by
    intro l hl
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hl
    have hfib : S.filter (fun a => f a = f a0) =
        univ.filter (fun b => P b ∧ f b = f a0) := by
      ext b
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      have := (Finset.mem_filter.mp ha0).2.2
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 ▸ this⟩, h3⟩
    rw [Finset.sum_congr rfl (g := fun _ =>
        ((univ.filter (fun b => Q b ∧ f b = f a0)).card : ℝ) /
          ((univ.filter (fun b => P b ∧ f b = f a0)).card : ℝ))
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
    rw [Finset.sum_const, hfib, nsmul_eq_mul]
    have hpos : (0 : ℝ) < ((univ.filter (fun b => P b ∧ f b = f a0)).card : ℝ) := by
      have : a0 ∈ univ.filter (fun b => P b ∧ f b = f a0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha0).2.1, rfl⟩
      exact_mod_cast Finset.card_pos.mpr ⟨a0, this⟩
    field_simp
  rw [Finset.sum_congr rfl hin]
  have hcard := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := univ.filter (fun b => Q b ∧ f b ∈ t)) (t := t)
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hsub : univ.filter (fun b => Q b ∧ f b ∈ t) ⊆ univ.filter (fun b => Q b ∧ f b ≠ h) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hx.1, ?_⟩
    obtain ⟨a0, ha0, he⟩ := Finset.mem_image.mp hx.2
    rw [← he]
    exact (Finset.mem_filter.mp ha0).2.2
  have heq : ∀ l ∈ t, (univ.filter (fun b => Q b ∧ f b ∈ t)).filter (fun a => f a = l) =
      univ.filter (fun b => Q b ∧ f b = l) := by
    intro l hl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ hl⟩, h3⟩
  rw [Finset.sum_congr rfl (fun l hl => by rw [heq l hl])] at hcard
  calc (∑ l ∈ t, ((univ.filter (fun b => Q b ∧ f b = l)).card : ℝ))
      = (((univ.filter (fun b => Q b ∧ f b ∈ t)).card : ℕ) : ℝ) := by
        rw [hcard]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub

end Basic

section Welfare

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

omit [Fintype A] [DecidableEq A] [DecidableEq L] in
theorem filter_bool_split (G : BMG A L) (S : Finset A) (g : A → ℝ) :
    ∑ a ∈ S, g a = ∑ a ∈ S.filter (fun a => G.isBaker a = true), g a +
      ∑ a ∈ S.filter (fun a => G.isBaker a = false), g a := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a => G.isBaker a = true)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp

omit [DecidableEq A] in
/-- Welfare is at most `Σ (1 - cost)` over the agents away from home (Observation 4 summed). -/
theorem welfare_le (G : BMG A L) (hG : ValidCosts G) (s : A → L) :
    welfare G s ≤ ∑ a ∈ univ.filter (fun a => s a ≠ G.home), (1 - G.p a (s a)) := by
  unfold welfare
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => s a = G.home)]
  have h0 : ∑ a ∈ univ.filter (fun a => s a = G.home), util G s a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [util_eq_of_home G s a (Finset.mem_filter.mp ha).2, hG.2 a, neg_zero]
  rw [h0, zero_add]
  set N := univ.filter (fun a => s a ≠ G.home) with hN
  have hsplit : ∑ a ∈ N, util G s a = ∑ a ∈ N, (util G s a + G.p a (s a)) -
      ∑ a ∈ N, G.p a (s a) := by
    rw [Finset.sum_add_distrib]; ring
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  gcongr
  have hB : N.filter (fun a => G.isBaker a = true) =
      univ.filter (fun a => G.isBaker a = true ∧ s a ≠ G.home) := by
    ext a; simp [hN, and_comm]
  have hM : N.filter (fun a => G.isBaker a = false) =
      univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home) := by
    ext a; simp [hN, and_comm]
  rw [filter_bool_split G N, hB, hM]
  have e1 : ∑ a ∈ univ.filter (fun a => G.isBaker a = true ∧ s a ≠ G.home),
      (util G s a + G.p a (s a)) =
      ∑ a ∈ univ.filter (fun a => G.isBaker a = true ∧ s a ≠ G.home),
      ((univ.filter (fun b => G.isBaker b = false ∧ s b = s a)).card : ℝ) /
        ((univ.filter (fun b => G.isBaker b = true ∧ s b = s a)).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    rw [util_eq_baker G s a ha'.2 ha'.1]
    simp [nB, nM]
  have e2 : ∑ a ∈ univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home),
      (util G s a + G.p a (s a)) =
      ∑ a ∈ univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home),
      ((univ.filter (fun b => G.isBaker b = true ∧ s b = s a)).card : ℝ) /
        ((univ.filter (fun b => G.isBaker b = false ∧ s b = s a)).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    rw [util_eq_miller G s a ha'.2 ha'.1]
    simp [nB, nM]
  rw [e1, e2]
  have r1 := ratio_sum_le (fun a => G.isBaker a = true) (fun a => G.isBaker a = false) s G.home
  have r2 := ratio_sum_le (fun a => G.isBaker a = false) (fun a => G.isBaker a = true) s G.home
  have hc : ((univ.filter (fun b => G.isBaker b = false ∧ s b ≠ G.home)).card : ℝ) +
      ((univ.filter (fun b => G.isBaker b = true ∧ s b ≠ G.home)).card : ℝ) = (N.card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := N)
      (fun a => G.isBaker a = true)
    rw [hB] at this
    have hM' : N.filter (fun a => ¬ G.isBaker a = true) =
        univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home) := by
      ext a; simp [hN, and_comm]
    rw [hM'] at this
    rw [add_comm]; exact_mod_cast this
  linarith

omit [DecidableEq A] in
/-- Observation 4: welfare at a mixed regular location. -/
theorem observation_4' (G : BMG A L) (s : A → L) (l : L) (hl : l ≠ G.home)
    (hb : 0 < nB G s l) (hm : 0 < nM G s l) :
    ∑ a ∈ univ.filter (fun a => s a = l), util G s a =
      (nB G s l : ℝ) + (nM G s l : ℝ) - ∑ a ∈ univ.filter (fun a => s a = l), G.p a l := by
  rw [filter_bool_split G, filter_bool_split G (univ.filter (fun a => s a = l))]
  have hB : (univ.filter (fun a => s a = l)).filter (fun a => G.isBaker a = true) =
      univ.filter (fun a => G.isBaker a = true ∧ s a = l) := by
    ext a; simp [and_comm]
  have hM : (univ.filter (fun a => s a = l)).filter (fun a => G.isBaker a = false) =
      univ.filter (fun a => G.isBaker a = false ∧ s a = l) := by
    ext a; simp [and_comm]
  rw [hB, hM]
  have e1 : ∑ a ∈ univ.filter (fun a => G.isBaker a = true ∧ s a = l), util G s a =
      ∑ a ∈ univ.filter (fun a => G.isBaker a = true ∧ s a = l),
        ((nM G s l : ℝ) / (nB G s l : ℝ) - G.p a l) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    rw [util_eq_baker G s a (ha'.2 ▸ hl) ha'.1, ha'.2]
  have e2 : ∑ a ∈ univ.filter (fun a => G.isBaker a = false ∧ s a = l), util G s a =
      ∑ a ∈ univ.filter (fun a => G.isBaker a = false ∧ s a = l),
        ((nB G s l : ℝ) / (nM G s l : ℝ) - G.p a l) := by
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    rw [util_eq_miller G s a (ha'.2 ▸ hl) ha'.1, ha'.2]
  rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have cb : ((univ.filter (fun a => G.isBaker a = true ∧ s a = l)).card : ℝ) = nB G s l := rfl
  have cm : ((univ.filter (fun a => G.isBaker a = false ∧ s a = l)).card : ℝ) = nM G s l := rfl
  rw [cb, cm]
  have hb' : (0 : ℝ) < nB G s l := by exact_mod_cast hb
  have hm' : (0 : ℝ) < nM G s l := by exact_mod_cast hm
  field_simp
  ring

end Welfare

section Simple

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

theorem util_alone_nonpos (G : BMG A L) (hG : ValidCosts G) (s : A → L) (a : A) (l : L)
    (hs : l ≠ G.home → ∀ b, b ≠ a → s b ≠ l) :
    util G (Function.update s a l) a ≤ 0 := by
  by_cases hl : l = G.home
  · subst hl
    rw [util_update_home G hG]
  have ht : Function.update s a l a = l := by simp
  have hother : ∀ b, b ≠ a → Function.update s a l b ≠ l := by
    intro b hb
    rw [Function.update_of_ne hb]
    exact hs hl b hb
  cases hba : G.isBaker a
  · rw [util_eq_miller G _ a (by rw [ht]; exact hl) hba, ht]
    have : nB G (Function.update s a l) l = 0 := by
      unfold nB
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b - ⟨hb1, hb2⟩
      by_cases hab : b = a
      · subst hab; rw [hba] at hb1; simp at hb1
      · exact hother b hab hb2
    rw [this, Nat.cast_zero, zero_div, zero_sub, neg_nonpos]
    exact hG.1 a l
  · rw [util_eq_baker G _ a (by rw [ht]; exact hl) hba, ht]
    have : nM G (Function.update s a l) l = 0 := by
      unfold nM
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b - ⟨hb1, hb2⟩
      by_cases hab : b = a
      · subst hab; rw [hba] at hb1; simp at hb1
      · exact hother b hab hb2
    rw [this, Nat.cast_zero, zero_div, zero_sub, neg_nonpos]
    exact hG.1 a l

/-- Observation 1. -/
theorem observation_1' (G : BMG A L) (hG : ValidCosts G) :
    IsPNE G (fun _ => G.home) := by
  intro a l
  rw [util_eq_of_home G (fun _ => G.home) a rfl, hG.2 a, neg_zero]
  exact util_alone_nonpos G hG _ a l (fun hl _ _ h => hl h.symm)

omit [DecidableEq A] in
theorem welfare_home (G : BMG A L) (hG : ValidCosts G) :
    welfare G (fun _ => G.home) = 0 := by
  unfold welfare
  apply Finset.sum_eq_zero
  intro a _
  rw [util_eq_of_home G _ a rfl, hG.2 a, neg_zero]

omit [DecidableEq A] in
/-- Observation 5. -/
theorem observation_5' (G : BMG A L) (hG : ValidCosts G) (h1 : ∀ a l, l ≠ G.home → 1 ≤ G.p a l) :
    (∀ s : A → L, welfare G s ≤ 0) ∧ welfare G (fun _ => G.home) = 0 := by
  refine ⟨fun s => ?_, welfare_home G hG⟩
  refine (welfare_le G hG s).trans ?_
  apply Finset.sum_nonpos
  intro a ha
  have := h1 a (s a) (Finset.mem_filter.mp ha).2
  linarith

/-- Lemma 6 (merging two mixed LAU locations). -/
theorem lemma_6' (b₁ m₁ b₂ m₂ : ℕ) (hb₁ : 0 < b₁) (hm₁ : 0 < m₁) (hb₂ : 0 < b₂) (hm₂ : 0 < m₂)
    (q : ℝ) (h₁B : 0 ≤ (m₁ : ℝ) / b₁ - q) (h₁M : 0 ≤ (b₁ : ℝ) / m₁ - q)
    (h₂B : 0 ≤ (m₂ : ℝ) / b₂ - q) (h₂M : 0 ≤ (b₂ : ℝ) / m₂ - q) :
    (0 ≤ ((m₁ + m₂ : ℕ) : ℝ) / ((b₁ + b₂ : ℕ) : ℝ) - q ∧
      0 ≤ ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) - q) ∧
    min ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂) ≤ ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) ∧
      ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) ≤ max ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂) := by
  have pb₁ : (0 : ℝ) < b₁ := by exact_mod_cast hb₁
  have pb₂ : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
  have pm₁ : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have pm₂ : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  push_cast
  have e1 : q * b₁ ≤ m₁ := by rw [sub_nonneg, le_div_iff₀ pb₁] at h₁B; linarith
  have e2 : q * m₁ ≤ b₁ := by rw [sub_nonneg, le_div_iff₀ pm₁] at h₁M; linarith
  have e3 : q * b₂ ≤ m₂ := by rw [sub_nonneg, le_div_iff₀ pb₂] at h₂B; linarith
  have e4 : q * m₂ ≤ b₂ := by rw [sub_nonneg, le_div_iff₀ pm₂] at h₂M; linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  · rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  · set r := min ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂)
    have r1 : r * m₁ ≤ b₁ := (le_div_iff₀ pm₁).mp (min_le_left _ _)
    have r2 : r * m₂ ≤ b₂ := (le_div_iff₀ pm₂).mp (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)]; linarith
  · set r := max ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂)
    have r1 : b₁ ≤ r * m₁ := (div_le_iff₀ pm₁).mp (le_max_left _ _)
    have r2 : b₂ ≤ r * m₂ := (div_le_iff₀ pm₂).mp (le_max_right _ _)
    rw [div_le_iff₀ (by linarith)]; linarith

end Simple

section Thm6

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

omit [DecidableEq A] in
theorem nB_le (G : BMG A L) (s : A → L) (l : L) :
    nB G s l ≤ (univ.filter (fun a => G.isBaker a = true)).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.1

omit [DecidableEq A] in
theorem nM_le (G : BMG A L) (s : A → L) (l : L) :
    nM G s l ≤ (univ.filter (fun a => G.isBaker a = false)).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.1

omit [DecidableEq A] in
theorem nB_pos_of (G : BMG A L) (s : A → L) (a : A) (h : G.isBaker a = true) :
    0 < nB G s (s a) :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩

omit [DecidableEq A] in
theorem nM_pos_of (G : BMG A L) (s : A → L) (a : A) (h : G.isBaker a = false) :
    0 < nM G s (s a) :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩⟩

omit [DecidableEq A] in
theorem nB_const (G : BMG A L) (l : L) :
    nB G (fun _ => l) l = (univ.filter (fun a => G.isBaker a = true)).card := by
  unfold nB; congr 1; ext a; simp

omit [DecidableEq A] in
theorem nM_const (G : BMG A L) (l : L) :
    nM G (fun _ => l) l = (univ.filter (fun a => G.isBaker a = false)).card := by
  unfold nM; congr 1; ext a; simp

/-- Theorem 6: with one baker paying `ε` and one miller paying `1 + ε`, the all-home profile is
the only PNE, while both agents meeting at a regular location has welfare `1 - 2ε > 0`. -/
theorem theorem_6' (G : BMG A L) (hG : ValidCosts G)
    (hB : (univ.filter (fun a => G.isBaker a = true)).card = 1)
    (hM : (univ.filter (fun a => G.isBaker a = false)).card = 1)
    (ε : ℝ) (hε0 : 0 < ε)
    (hpB : ∀ a l, G.isBaker a = true → l ≠ G.home → G.p a l = ε)
    (hpM : ∀ a l, G.isBaker a = false → l ≠ G.home → G.p a l = 1 + ε) :
    (∀ s : A → L, IsPNE G s ↔ s = fun _ => G.home) ∧
      ∀ l : L, l ≠ G.home → welfare G (fun _ => l) = 1 - 2 * ε := by
  refine ⟨fun s => ⟨fun hs => ?_, fun h => h ▸ observation_1' G hG⟩, fun l hl => ?_⟩
  · by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, s a ≠ G.home := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hnn := util_nonneg_of_pne G hG s hs
    obtain ⟨m, hm, hsm⟩ : ∃ m, G.isBaker m = false ∧ s m ≠ G.home := by
      cases hba : G.isBaker a
      · exact ⟨a, hba, ha⟩
      · have hu := hnn a
        rw [util_eq_baker G s a ha hba, hpB a _ hba ha] at hu
        have hpos : 0 < nM G s (s a) := by
          by_contra h0
          have : nM G s (s a) = 0 := by omega
          rw [this, Nat.cast_zero, zero_div] at hu
          linarith
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
        have hm' := (Finset.mem_filter.mp hm).2
        exact ⟨m, hm'.1, hm'.2 ▸ ha⟩
    have hu := hnn m
    rw [util_eq_miller G s m hsm hm, hpM m _ hm hsm] at hu
    have h1 : (nB G s (s m) : ℝ) ≤ 1 := by exact_mod_cast hB ▸ nB_le G s (s m)
    have h2 : (1 : ℝ) ≤ nM G s (s m) := by exact_mod_cast nM_pos_of G s m hm
    have : (nB G s (s m) : ℝ) / nM G s (s m) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    linarith
  · unfold welfare
    rw [filter_bool_split G]
    have e1 : ∀ a ∈ univ.filter (fun a => G.isBaker a = true), util G (fun _ => l) a = 1 - ε := by
      intro a ha
      have hb := (Finset.mem_filter.mp ha).2
      rw [util_eq_baker G _ a hl hb, nB_const, nM_const, hB, hM, hpB a l hb hl]
      norm_num
    have e2 : ∀ a ∈ univ.filter (fun a => G.isBaker a = false),
        util G (fun _ => l) a = -ε := by
      intro a ha
      have hb := (Finset.mem_filter.mp ha).2
      rw [util_eq_miller G _ a hl hb, nB_const, nM_const, hB, hM, hpM a l hb hl]
      norm_num
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
      hB, hM]
    simp only [one_smul]
    ring

end Thm6

section Lemma5Upper

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

omit [DecidableEq A] in
theorem card_nonhome (G : BMG A L) (s : A → L) :
    (univ.filter (fun a => s a ≠ G.home)).card =
      (univ.filter (fun a => G.isBaker a = true ∧ s a ≠ G.home)).card +
      (univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter (fun a => s a ≠ G.home))
    (fun a => G.isBaker a = true)]
  congr 2
  · ext a; simp [and_comm]
  · ext a; simp [and_comm]

theorem pne_baker_bound (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hLAU : IsLAUWith G q)
    (s : A → L) (hs : IsPNE G s) :
    q * (univ.filter (fun a => G.isBaker a = true ∧ s a ≠ G.home)).card ≤
      (univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home)).card := by
  have r := ratio_sum_le (fun a => G.isBaker a = true) (fun a => G.isBaker a = false) s G.home
  refine le_trans ?_ r
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro a ha
  have ha' := (Finset.mem_filter.mp ha).2
  have hu := util_nonneg_of_pne G hG s hs a
  rw [util_eq_baker G s a ha'.2 ha'.1, hLAU a _ ha'.2] at hu
  have : (nM G s (s a) : ℝ) / nB G s (s a) =
      ((univ.filter (fun b => G.isBaker b = false ∧ s b = s a)).card : ℝ) /
        ((univ.filter (fun b => G.isBaker b = true ∧ s b = s a)).card : ℝ) := rfl
  linarith

/-- Upper half of Lemma 5. -/
theorem lemma_5_upper (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (s : A → L) (hs : IsPNE G s) :
    welfare G s ≤ (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q) := by
  set NB := (univ.filter (fun a => G.isBaker a = true)).card
  set NM := (univ.filter (fun a => G.isBaker a = false)).card
  set Bp := (univ.filter (fun a => G.isBaker a = true ∧ s a ≠ G.home)).card with hBp
  set Mp := (univ.filter (fun a => G.isBaker a = false ∧ s a ≠ G.home)).card with hMp
  have hw := welfare_le G hG s
  rw [Finset.sum_congr rfl (g := fun _ => 1 - q)
    (fun a ha => by rw [hLAU a _ (Finset.mem_filter.mp ha).2]),
    Finset.sum_const, nsmul_eq_mul, card_nonhome] at hw
  have hBNB : Bp ≤ NB := Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1)
  have hMNM : Mp ≤ NM := Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.1)
  have hqB := pne_baker_bound G hG q hLAU s hs
  have hBfl : Bp ≤ ⌊(NM : ℝ) / q⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hq0]
    have : (Mp : ℝ) ≤ NM := by exact_mod_cast hMNM
    linarith
  have hBX : Bp ≤ min NB ⌊(NM : ℝ) / q⌋₊ := le_min hBNB hBfl
  have h1 : ((Bp + Mp : ℕ) : ℝ) ≤ ((min NB ⌊(NM : ℝ) / q⌋₊ : ℕ) : ℝ) + (NM : ℝ) := by
    rw [Nat.cast_add]
    have a1 : (Bp : ℝ) ≤ ((min NB ⌊(NM : ℝ) / q⌋₊ : ℕ) : ℝ) := by exact_mod_cast hBX
    have a2 : (Mp : ℝ) ≤ NM := by exact_mod_cast hMNM
    linarith
  refine hw.trans ?_
  exact mul_le_mul_of_nonneg_right h1 (by linarith)

end Lemma5Upper

section Lemma5Exists

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

omit [DecidableEq A] in
theorem card_at (G : BMG A L) (s : A → L) (l : L) :
    (univ.filter (fun a => s a = l)).card = nB G s l + nM G s l := by
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter (fun a => s a = l))
    (fun a => G.isBaker a = true)]
  unfold nB nM
  congr 2
  · ext a; simp [and_comm]
  · ext a; simp [and_comm]

/-- Constructive half of Lemma 5: all millers and `x*` bakers at one regular location. -/
theorem lemma_5_exists (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = false)).card ≤
      (univ.filter (fun a => G.isBaker a = true)).card) :
    ∃ s : A → L, IsPNE G s ∧ welfare G s =
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q) := by
  set NB := (univ.filter (fun a => G.isBaker a = true)).card with hNB
  set NM := (univ.filter (fun a => G.isBaker a = false)).card with hNM
  set X := min NB ⌊(NM : ℝ) / q⌋₊ with hX
  have hXNB : X ≤ NB := min_le_left _ _
  have hXq : (X : ℝ) * q ≤ NM := by
    have h1 : (X : ℝ) ≤ ⌊(NM : ℝ) / q⌋₊ := by exact_mod_cast min_le_right _ _
    have h2 : (⌊(NM : ℝ) / q⌋₊ : ℝ) ≤ (NM : ℝ) / q := Nat.floor_le (by positivity)
    have := h1.trans h2
    rwa [le_div_iff₀ hq0] at this
  have hNMX : NM ≤ X := by
    refine le_min hBM (Nat.le_floor ?_)
    rw [le_div_iff₀ hq0]
    have : (0 : ℝ) ≤ NM := by positivity
    nlinarith
  have hXlt : X < NB → (NM : ℝ) < q * (X + 1) := by
    intro hlt
    have hfl : ⌊(NM : ℝ) / q⌋₊ < NB := by
      by_contra hc
      push Not at hc
      rw [hX, min_eq_left hc] at hlt
      exact lt_irrefl _ hlt
    have hXe : X = ⌊(NM : ℝ) / q⌋₊ := min_eq_right hfl.le
    have := Nat.lt_floor_add_one ((NM : ℝ) / q)
    rw [← hXe, div_lt_iff₀ hq0] at this
    linarith
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hXNB
  have hTb : ∀ b ∈ T, G.isBaker b = true := fun b hb =>
    (Finset.mem_filter.mp (hTsub hb)).2
  set s : A → L := fun a => if G.isBaker a = false ∨ a ∈ T then l₀ else G.home with hsdef
  have hs0 : ∀ b, s b = l₀ ↔ (G.isBaker b = false ∨ b ∈ T) := by
    intro b
    simp only [hsdef]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]; exact fun e => hl₀ e.symm
  have hsh : ∀ b, s b ≠ l₀ → s b = G.home := by
    intro b hb
    simp only [hsdef] at hb ⊢
    split_ifs at hb ⊢ with h
    · exact absurd rfl hb
    · rfl
  have hnB : nB G s l₀ = X := by
    rw [← hTcard]; unfold nB; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs0]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · rw [h1] at h2; simp at h2
      · exact h2
    · intro h; exact ⟨hTb b h, Or.inr h⟩
  have hnM : nM G s l₀ = NM := by
    unfold nM; congr 1; ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs0]
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · intro h; exact ⟨h, Or.inl h⟩
  refine ⟨s, ?_, ?_⟩
  · intro a l
    by_cases hla : l = s a
    · rw [hla, Function.update_eq_self]
    by_cases hsa : s a = l₀
    · -- an active agent
      have hnn : 0 ≤ util G s a := by
        cases hba : G.isBaker a
        · rw [util_eq_miller G s a (hsa ▸ hl₀) hba, hsa, hnB, hnM, hLAU a l₀ hl₀]
          have hpos : 0 < NM := by
            rw [hNM]; exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩
          have hp : (0 : ℝ) < NM := by exact_mod_cast hpos
          have : (1 : ℝ) ≤ (X : ℝ) / NM := by
            rw [le_div_iff₀ hp, one_mul]; exact_mod_cast hNMX
          linarith
        · rw [util_eq_baker G s a (hsa ▸ hl₀) hba, hsa, hnB, hnM, hLAU a l₀ hl₀]
          have haT : a ∈ T := ((hs0 a).mp hsa).resolve_left (by rw [hba]; simp)
          have hp : (0 : ℝ) < X := by
            rw [← hTcard]; exact_mod_cast Finset.card_pos.mpr ⟨a, haT⟩
          rw [sub_nonneg, le_div_iff₀ hp]; linarith
      refine le_trans ?_ hnn
      apply util_alone_nonpos G hG s a l
      intro hlh b _ hb
      by_cases hb0 : s b = l₀
      · exact hla (hb.symm.trans (hb0.trans hsa.symm))
      · exact hlh ((hb.symm.trans (hsh b hb0)))
    · -- an agent at home
      have hah := hsh a hsa
      rw [util_eq_of_home G s a hah, hG.2 a, neg_zero]
      by_cases hl0 : l = l₀
      · subst hl0
        have hba : G.isBaker a = true := by
          by_contra h
          exact hsa ((hs0 a).mpr (Or.inl (by simpa using h)))
        have haT : a ∉ T := fun h => hsa ((hs0 a).mpr (Or.inr h))
        have hXlt' : X < NB := by
          rw [← hTcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset hTsub]
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, haT⟩
        have key := hXlt hXlt'
        have ht : Function.update s a l a = l := by simp
        rw [util_eq_baker G _ a (by rw [ht]; exact hl₀) hba, ht, hLAU a l hl₀]
        have hnB' : nB G (Function.update s a l) l = X + 1 := by
          rw [← hTcard, ← Finset.card_insert_of_notMem haT]
          unfold nB; congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hab : b = a
          · subst hab; simp [hba]
          · rw [Function.update_of_ne hab, hs0]
            constructor
            · rintro ⟨h1, h2 | h2⟩
              · rw [h1] at h2; simp at h2
              · exact Or.inr h2
            · rintro (h | h)
              · exact absurd h hab
              · exact ⟨hTb b h, Or.inr h⟩
        have hnM' : nM G (Function.update s a l) l = NM := by
          unfold nM; congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hab : b = a
          · subst hab; simp [hba]
          · rw [Function.update_of_ne hab, hs0]
            constructor
            · rintro ⟨h1, _⟩; exact h1
            · intro h; exact ⟨h, Or.inl h⟩
        rw [hnB', hnM']
        push_cast
        rw [sub_nonpos, div_le_iff₀ (by have : (0:ℝ) ≤ X := Nat.cast_nonneg X; linarith)]
        linarith
      · apply util_alone_nonpos G hG s a l
        intro hlh b _ hb
        by_cases hb0 : s b = l₀
        · exact hl0 (hb.symm.trans hb0)
        · exact hlh (hb.symm.trans (hsh b hb0))
  · -- welfare
    by_cases hNM0 : NM = 0
    · have hX0 : X = 0 := by
        have : (X : ℝ) * q ≤ 0 := by rw [hNM0] at hXq; exact_mod_cast hXq
        have : (X : ℝ) ≤ 0 := by nlinarith
        exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le X)
      have hT0 : T = ∅ := by rw [← Finset.card_eq_zero, hTcard, hX0]
      have hsall : s = fun _ => G.home := by
        funext b
        apply hsh
        rw [Ne, hs0, hT0]
        rintro (h | h)
        · have : b ∈ univ.filter (fun a => G.isBaker a = false) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          have hc : (univ.filter (fun a => G.isBaker a = false)).card = 0 := hNM.symm.trans hNM0
          rw [Finset.card_eq_zero.mp hc] at this
          exact Finset.notMem_empty b this
        · simp at h
      rw [hsall, welfare_home G hG, hX0, hNM0]
      simp
    · have hNMp : 0 < NM := Nat.pos_of_ne_zero hNM0
      unfold welfare
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => s a = l₀)]
      have h2 : ∑ a ∈ univ.filter (fun a => ¬ s a = l₀), util G s a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [util_eq_of_home G s a (hsh a (Finset.mem_filter.mp ha).2), hG.2 a, neg_zero]
      rw [h2, add_zero, observation_4' G s l₀ hl₀ (by rw [hnB]; omega) (by rw [hnM]; omega)]
      rw [Finset.sum_congr rfl (g := fun _ => q) (fun a _ => hLAU a l₀ hl₀),
        Finset.sum_const, nsmul_eq_mul, card_at G s l₀, hnB, hnM]
      push_cast
      ring

end Lemma5Exists

section Thm4

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

omit [DecidableEq A] [DecidableEq L] in
theorem card_split (G : BMG A L) :
    Fintype.card A = (univ.filter (fun a => G.isBaker a = true)).card +
      (univ.filter (fun a => G.isBaker a = false)).card := by
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := univ)
    (fun a => G.isBaker a = true)]
  congr 2
  ext a; simp

omit [DecidableEq A] in
theorem welfare_le_card (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (s : A → L) :
    welfare G s ≤ (Fintype.card A : ℝ) * (1 - q) := by
  refine (welfare_le G hG s).trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => 1 - q)
    (fun a ha => by rw [hLAU a _ (Finset.mem_filter.mp ha).2]),
    Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact_mod_cast (Finset.card_le_univ _)

omit [DecidableEq A] in
theorem welfare_const (G : BMG A L) (q : ℝ) (hLAU : IsLAUWith G q) (l₀ : L)
    (hl₀ : l₀ ≠ G.home) (hB : 1 ≤ (univ.filter (fun a => G.isBaker a = true)).card)
    (hM : 1 ≤ (univ.filter (fun a => G.isBaker a = false)).card) :
    welfare G (fun _ => l₀) = (Fintype.card A : ℝ) * (1 - q) := by
  unfold welfare
  have hu : univ.filter (fun a => (fun _ => l₀) a = l₀) = (univ : Finset A) :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  rw [← hu, observation_4' G _ l₀ hl₀ (by rw [nB_const]; omega) (by rw [nM_const]; omega),
    hu, Finset.sum_congr rfl (g := fun _ => q) (fun a _ => hLAU a l₀ hl₀), Finset.sum_const,
    nsmul_eq_mul, nB_const, nM_const, Finset.card_univ, card_split G]
  push_cast
  ring

/-- Theorem 4 (one miller, at least one baker, LAU cost `q ∈ (1/2, 1)`). -/
theorem theorem_4' (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq1 : 1 / 2 < q) (hq2 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hM : (univ.filter (fun a => G.isBaker a = false)).card = 1)
    (hB : 1 ≤ (univ.filter (fun a => G.isBaker a = true)).card) :
    (∃ s : A → L, IsPNE G s ∧ welfare G s = 2 * (1 - q)) ∧
      (∀ s : A → L, IsPNE G s → welfare G s ≤ 2 * (1 - q)) ∧
      (∀ s : A → L, welfare G s ≤ (Fintype.card A : ℝ) * (1 - q)) ∧
      welfare G (fun _ => l₀) = (Fintype.card A : ℝ) * (1 - q) := by
  have hq0 : 0 < q := by linarith
  have hfl : ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ = 1 := by
    rw [hM, Nat.cast_one, Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [Nat.cast_one, le_div_iff₀ hq0]; linarith
    · rw [Nat.cast_one, div_lt_iff₀ hq0]; linarith
  have hX : min (univ.filter (fun a => G.isBaker a = true)).card
      ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ = 1 := by
    rw [hfl]; omega
  have hBM : (univ.filter (fun a => G.isBaker a = false)).card ≤
      (univ.filter (fun a => G.isBaker a = true)).card := by omega
  refine ⟨?_, fun s hs => ?_, welfare_le_card G hG q hq2 hLAU,
    welfare_const G q hLAU l₀ hl₀ hB (by omega)⟩
  · obtain ⟨s, hs, hw⟩ := lemma_5_exists G hG q hq0 hq2 hLAU l₀ hl₀ hBM
    refine ⟨s, hs, ?_⟩
    rw [hw, hX, hM]; norm_num
  · have := lemma_5_upper G hG q hq0 hq2 hLAU s hs
    rw [hX, hM] at this
    norm_num at this
    linarith

/-- Corollary 3 (2): with `nB = nM`, LAU instances with `0 < q < 1` have a socially optimal PNE. -/
theorem corollary_3_2' (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = true)).card =
      (univ.filter (fun a => G.isBaker a = false)).card) :
    ∃ s : A → L, IsPNE G s ∧ ∀ t : A → L, welfare G t ≤ welfare G s := by
  obtain ⟨s, hs, hw⟩ := lemma_5_exists G hG q hq0 hq1 hLAU l₀ hl₀ hBM.ge
  refine ⟨s, hs, fun t => (welfare_le_card G hG q hq1 hLAU t).trans (le_of_eq ?_)⟩
  rw [hw]
  have hfl : (univ.filter (fun a => G.isBaker a = true)).card ≤
      ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ := by
    apply Nat.le_floor
    rw [hBM, le_div_iff₀ hq0]
    have : (0 : ℝ) ≤ ((univ.filter (fun a => G.isBaker a = false)).card : ℝ) := by positivity
    nlinarith
  rw [min_eq_left hfl, card_split G]
  push_cast
  ring

end Thm4

section Thm3Aux

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

theorem choose_step (o e : ℕ) :
    Real.log (((o + 1 + e).choose (o + 1) : ℕ) : ℝ) - Real.log (((o + e).choose o : ℕ) : ℝ) =
      Real.log (1 + (e : ℝ) / ((o : ℝ) + 1)) := by
  have h := Nat.add_one_mul_choose_eq (o + e) o
  have he : o + 1 + e = o + e + 1 := by ring
  rw [he]
  have hC : 0 < (o + e).choose o := Nat.choose_pos (by omega)
  have hC' : 0 < (o + e + 1).choose (o + 1) := Nat.choose_pos (by omega)
  have hCr : (0 : ℝ) < ((o + e).choose o : ℝ) := by exact_mod_cast hC
  have hCr' : (0 : ℝ) < ((o + e + 1).choose (o + 1) : ℝ) := by exact_mod_cast hC'
  have hr : ((o : ℝ) + e + 1) * ((o + e).choose o : ℝ) =
      ((o + e + 1).choose (o + 1) : ℝ) * ((o : ℝ) + 1) := by exact_mod_cast h
  rw [← Real.log_div hCr'.ne' hCr.ne']
  congr 1
  have ho : (0 : ℝ) < (o : ℝ) + 1 := by positivity
  rw [div_eq_iff hCr.ne']
  field_simp
  linarith

omit [DecidableEq L] in
theorem nB_update_baker (G : BMG A L) [DecidableEq L] (s : A → L) (a : A) (l l' : L)
    (hba : G.isBaker a = true) :
    nB G (Function.update s a l) l' + (if s a = l' then 1 else 0) =
      nB G s l' + (if l = l' then 1 else 0) := by
  unfold nB
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sum_congr rfl (fun b hb => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])]
  simp only [Function.update_self, hba, true_and]
  ring

theorem nM_update_baker (G : BMG A L) (s : A → L) (a : A) (l l' : L)
    (hba : G.isBaker a = true) :
    nM G (Function.update s a l) l' = nM G s l' := by
  unfold nM; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hab : b = a
  · subst hab; simp [hba]
  · rw [Function.update_of_ne hab]

/-- The game with the two agent types exchanged. -/
def BMG.swap (G : BMG A L) : BMG A L := ⟨fun a => !G.isBaker a, G.home, G.p⟩

omit [DecidableEq A] in
theorem nB_swap (G : BMG A L) (s : A → L) (l : L) : nB G.swap s l = nM G s l := by
  unfold nB nM BMG.swap; congr 1; ext b; simp

omit [DecidableEq A] in
theorem nM_swap (G : BMG A L) (s : A → L) (l : L) : nM G.swap s l = nB G s l := by
  unfold nB nM BMG.swap; congr 1; ext b; simp

omit [DecidableEq A] in
theorem util_swap (G : BMG A L) (s : A → L) (a : A) : util G.swap s a = util G s a := by
  unfold util
  rw [nB_swap, nM_swap]
  simp only [BMG.swap]
  by_cases hb : G.isBaker a = true <;> simp [hb]

omit [DecidableEq A] in
theorem potential_swap [Fintype L] (G : BMG A L) (c : A → ℝ) (s : A → L) :
    potentialLU G.swap c s = potentialLU G c s := by
  unfold potentialLU
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [nB_swap, nM_swap, add_comm (nM G s l), Nat.choose_symm_add]

end Thm3Aux

section Thm3

variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

theorem potential_step_baker [Fintype L] (G : BMG A L) (c : A → ℝ) (hG : ValidCosts G)
    (hLU : IsLocationUniformWith G c) (s : A → L) (a : A) (l : L)
    (hba : G.isBaker a = true) (himp : IsImproving G s a l) :
    potentialLU G c s < potentialLU G c (Function.update s a l) := by
  set t := Function.update s a l with ht
  have hl : l ≠ s a := by
    rintro rfl
    simp [IsImproving] at himp
  set l1 := s a with hl1
  have hBeq := nB_update_baker G s a l
  have hBl : nB G t l = nB G s l + 1 := by
    have := hBeq l hba
    rw [if_neg (Ne.symm hl), if_pos rfl] at this
    omega
  have hBl1 : nB G t l1 + 1 = nB G s l1 := by
    have := hBeq l1 hba
    rw [if_pos rfl, if_neg hl] at this
    omega
  have hBo : ∀ l', l' ≠ l → l' ≠ l1 → nB G t l' = nB G s l' := by
    intro l' h1 h2
    have := hBeq l' hba
    rw [if_neg (Ne.symm h2), if_neg (Ne.symm h1)] at this
    omega
  have hMeq : ∀ l', nM G t l' = nM G s l' := fun l' => nM_update_baker G s a l l' hba
  have hta : t a = l := by simp [t]
  -- the binomial part
  have hBdiff : (∑ l' ∈ univ.filter (fun l' => l' ≠ G.home),
        Real.log ((Nat.choose (nB G t l' + nM G t l') (nB G t l') : ℕ) : ℝ)) -
      (∑ l' ∈ univ.filter (fun l' => l' ≠ G.home),
        Real.log ((Nat.choose (nB G s l' + nM G s l') (nB G s l') : ℕ) : ℝ)) =
      (if l ≠ G.home then Real.log (1 + (nM G s l : ℝ) / ((nB G s l : ℝ) + 1)) else 0) +
      (if l1 ≠ G.home then -Real.log (1 + (nM G s l1 : ℝ) / ((nB G t l1 : ℝ) + 1)) else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add l l1 hl]
    · congr 1
      · split_ifs with h
        · rw [hBl, hMeq l]; exact choose_step _ _
        · ring
      · split_ifs with h
        · rw [hMeq l1, ← hBl1]
          linarith [choose_step (nB G t l1) (nM G s l1)]
        · ring
    · intro l' _ hl'
      rw [hBo l' hl'.1 hl'.2, hMeq l']
      split_ifs <;> ring
    · intro h; exact absurd (Finset.mem_univ l) h
    · intro h; exact absurd (Finset.mem_univ l1) h
  -- the cost part
  have hCdiff : (∑ b ∈ univ.filter (fun b => t b ≠ G.home), Real.log (1 + c b)) -
      (∑ b ∈ univ.filter (fun b => s b ≠ G.home), Real.log (1 + c b)) =
      (if l ≠ G.home then Real.log (1 + c a) else 0) -
        (if l1 ≠ G.home then Real.log (1 + c a) else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a]
    · rw [hta]
    · intro b _ hb
      have : t b = s b := Function.update_of_ne hb _ _
      rw [this]; ring
    · intro h; exact absurd (Finset.mem_univ a) h
  have hc : 0 ≤ c a := by
    by_cases h : l = G.home
    · rw [← hLU a l1 (fun e => hl (h.trans e.symm))]; exact hG.1 _ _
    · rw [← hLU a l h]; exact hG.1 _ _
  have hdiff : potentialLU G c t - potentialLU G c s =
      ((if l ≠ G.home then Real.log (1 + (nM G s l : ℝ) / ((nB G s l : ℝ) + 1)) else 0) +
      (if l1 ≠ G.home then -Real.log (1 + (nM G s l1 : ℝ) / ((nB G t l1 : ℝ) + 1)) else 0)) -
      ((if l ≠ G.home then Real.log (1 + c a) else 0) -
        (if l1 ≠ G.home then Real.log (1 + c a) else 0)) := by
    rw [← hBdiff, ← hCdiff]; unfold potentialLU; ring
  have hB1 : ((nB G t l1 : ℝ) + 1) = (nB G s l1 : ℝ) := by exact_mod_cast hBl1
  rw [← sub_pos, hdiff]
  unfold IsImproving at himp
  by_cases h : l = G.home
  · have h1 : l1 ≠ G.home := fun e => hl (h.trans e.symm)
    rw [if_neg (not_not.mpr h), if_pos h1, if_neg (not_not.mpr h), if_pos h1, hB1]
    rw [util_eq_of_home G t a (hta.trans h), hG.2 a, neg_zero,
      util_eq_baker G s a h1 hba, hLU a _ h1] at himp
    have hpos : (0 : ℝ) < 1 + (nM G s l1 : ℝ) / (nB G s l1 : ℝ) := by positivity
    have := Real.log_lt_log hpos (show 1 + (nM G s l1 : ℝ) / (nB G s l1 : ℝ) < 1 + c a by linarith)
    linarith
  · by_cases h1 : l1 = G.home
    · rw [if_pos h, if_neg (not_not.mpr h1), if_pos h, if_neg (not_not.mpr h1)]
      rw [util_eq_of_home G s a h1, hG.2 a, neg_zero,
        util_eq_baker G t a (by rw [hta]; exact h) hba, hta, hLU a l h, hBl, hMeq l] at himp
      push_cast at himp
      have := Real.log_lt_log (by linarith : (0 : ℝ) < 1 + c a)
        (show 1 + c a < 1 + (nM G s l : ℝ) / ((nB G s l : ℝ) + 1) by linarith)
      linarith
    · rw [if_pos h, if_pos h1, if_pos h, if_pos h1, hB1]
      rw [util_eq_baker G s a h1 hba, hLU a _ h1,
        util_eq_baker G t a (by rw [hta]; exact h) hba, hta, hLU a l h, hBl, hMeq l] at himp
      push_cast at himp
      have hpos : (0 : ℝ) < 1 + (nM G s l1 : ℝ) / (nB G s l1 : ℝ) := by positivity
      have := Real.log_lt_log hpos
        (show 1 + (nM G s l1 : ℝ) / (nB G s l1 : ℝ) <
          1 + (nM G s l : ℝ) / ((nB G s l : ℝ) + 1) by linarith)
      linarith

/-- Theorem 3, potential part: in a location-uniform instance every improving move strictly
increases the potential `Φ'`. -/
theorem theorem_3_potential' [Fintype L] (G : BMG A L) (c : A → ℝ) (hG : ValidCosts G)
    (hLU : IsLocationUniformWith G c) (s : A → L) (a : A) (l : L)
    (himp : IsImproving G s a l) :
    potentialLU G c s < potentialLU G c (Function.update s a l) := by
  cases hba : G.isBaker a
  · have hG' : ValidCosts G.swap := hG
    have hLU' : IsLocationUniformWith G.swap c := hLU
    have himp' : IsImproving G.swap s a l := by
      unfold IsImproving; rw [util_swap, util_swap]; exact himp
    have hba' : G.swap.isBaker a = true := by simp [BMG.swap, hba]
    have := potential_step_baker G.swap c hG' hLU' s a l hba' himp'
    rwa [potential_swap, potential_swap] at this
  · exact potential_step_baker G c hG hLU s a l hba himp

/-- Theorem 3: location-uniform instances have the finite improvement property. -/
theorem theorem_3' [Fintype L] (G : BMG A L) (c : A → ℝ) (hG : ValidCosts G)
    (hLU : IsLocationUniformWith G c) : HasFIP G := by
  rintro ⟨s, hs⟩
  have hmono : StrictMono (fun i => potentialLU G c (s i)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨a, l, he, himp⟩ := hs n
    rw [he]
    exact theorem_3_potential' G c hG hLU (s n) a l himp
  exact not_injective_infinite_finite s (fun i j hij => hmono.injective (by simp only [hij]))

end Thm3

/-- Observation 1: the all-home profile is a pure Nash equilibrium. -/
theorem observation_1 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) :
    IsPNE G (fun _ => G.home) :=
  observation_1' G hG

/-- Theorem 3 (potential): in an LU instance every improving move strictly increases `Φ'`. -/
theorem theorem_3_potential {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L]
    [DecidableEq L] (G : BMG A L) (c : A → ℝ) (hG : ValidCosts G)
    (hLU : IsLocationUniformWith G c) (s : A → L) (a : A) (l : L)
    (himp : IsImproving G s a l) :
    potentialLU G c s < potentialLU G c (Function.update s a l) :=
  theorem_3_potential' G c hG hLU s a l himp

/-- Theorem 3: LU instances have the finite improvement property. -/
theorem theorem_3 {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
    (G : BMG A L) (c : A → ℝ) (hG : ValidCosts G) (hLU : IsLocationUniformWith G c) :
    HasFIP G :=
  theorem_3' G c hG hLU

/-- Observation 4: welfare of a mixed regular location. -/
theorem observation_4 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (s : A → L) (l : L) (hl : l ≠ G.home) (hb : 0 < nB G s l)
    (hm : 0 < nM G s l) :
    ∑ a ∈ univ.filter (fun a => s a = l), util G s a =
      (nB G s l : ℝ) + (nM G s l : ℝ) - ∑ a ∈ univ.filter (fun a => s a = l), G.p a l :=
  observation_4' G s l hl hb hm

/-- Observation 5: if every regular cost is at least 1, the optimum welfare is 0. -/
theorem observation_5 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (h1 : ∀ a l, l ≠ G.home → 1 ≤ G.p a l) :
    (∀ s : A → L, welfare G s ≤ 0) ∧ welfare G (fun _ => G.home) = 0 :=
  observation_5' G hG h1

/-- Theorem 4: one miller, at least one baker, LAU cost `q ∈ (1/2, 1)`: the best PNE has
welfare `2(1 - q)`, while the optimum is `n(1 - q)`, attained by everyone meeting. -/
theorem theorem_4 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq1 : 1 / 2 < q) (hq2 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hM : (univ.filter (fun a => G.isBaker a = false)).card = 1)
    (hB : 1 ≤ (univ.filter (fun a => G.isBaker a = true)).card) :
    (∃ s : A → L, IsPNE G s ∧ welfare G s = 2 * (1 - q)) ∧
      (∀ s : A → L, IsPNE G s → welfare G s ≤ 2 * (1 - q)) ∧
      (∀ s : A → L, welfare G s ≤ (Fintype.card A : ℝ) * (1 - q)) ∧
      welfare G (fun _ => l₀) = (Fintype.card A : ℝ) * (1 - q) :=
  theorem_4' G hG q hq1 hq2 hLAU l₀ hl₀ hM hB

/-- Lemma 6: merging two mixed LAU locations keeps all utilities non-negative, and the merged
baker-to-miller ratio lies between the two original ratios. -/
theorem lemma_6 (b₁ m₁ b₂ m₂ : ℕ) (hb₁ : 0 < b₁) (hm₁ : 0 < m₁) (hb₂ : 0 < b₂) (hm₂ : 0 < m₂)
    (q : ℝ) (h₁B : 0 ≤ (m₁ : ℝ) / b₁ - q) (h₁M : 0 ≤ (b₁ : ℝ) / m₁ - q)
    (h₂B : 0 ≤ (m₂ : ℝ) / b₂ - q) (h₂M : 0 ≤ (b₂ : ℝ) / m₂ - q) :
    (0 ≤ ((m₁ + m₂ : ℕ) : ℝ) / ((b₁ + b₂ : ℕ) : ℝ) - q ∧
      0 ≤ ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) - q) ∧
    min ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂) ≤ ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) ∧
      ((b₁ + b₂ : ℕ) : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) ≤ max ((b₁ : ℝ) / m₁) ((b₂ : ℝ) / m₂) :=
  lemma_6' b₁ m₁ b₂ m₂ hb₁ hm₁ hb₂ hm₂ q h₁B h₁M h₂B h₂M

/-- Lemma 5: for LAU costs `0 < q < 1` and `nB ≥ nM`, the maximum PNE welfare is
`(x* + nM)(1 - q)` with `x* = min(nB, ⌊nM / q⌋)`. -/
theorem lemma_5_arch {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = false)).card ≤
      (univ.filter (fun a => G.isBaker a = true)).card) :
    (∃ s : A → L, IsPNE G s ∧ welfare G s =
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q)) ∧
    ∀ s : A → L, IsPNE G s → welfare G s ≤
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q) :=
  ⟨lemma_5_exists G hG q hq0 hq1 hLAU l₀ hl₀ hBM, lemma_5_upper G hG q hq0 hq1 hLAU⟩

/-- Corollary 3 (2): balanced LAU instances with `0 < q < 1` have a socially optimal PNE. -/
theorem corollary_3_2 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = true)).card =
      (univ.filter (fun a => G.isBaker a = false)).card) :
    ∃ s : A → L, IsPNE G s ∧ ∀ t : A → L, welfare G t ≤ welfare G s :=
  corollary_3_2' G hG q hq0 hq1 hLAU l₀ hl₀ hBM

/-- Theorem 6: with one baker paying `ε` and one miller paying `1 + ε` (`0 < ε < 1/2`), the
all-home profile is the unique PNE (welfare 0), while both agents meeting at a regular location
has welfare `1 - 2ε > 0`, so the price of stability is unbounded. The paper uses two locations;
the statement holds for any set of locations. -/
theorem theorem_6 {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G)
    (hB : (univ.filter (fun a => G.isBaker a = true)).card = 1)
    (hM : (univ.filter (fun a => G.isBaker a = false)).card = 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hpB : ∀ a l, G.isBaker a = true → l ≠ G.home → G.p a l = ε)
    (hpM : ∀ a l, G.isBaker a = false → l ≠ G.home → G.p a l = 1 + ε) :
    (∀ s : A → L, IsPNE G s ↔ s = fun _ => G.home) ∧
      (∀ l : L, l ≠ G.home → welfare G (fun _ => l) = 1 - 2 * ε) ∧ 0 < 1 - 2 * ε :=
  ⟨(theorem_6' G hG hB hM ε hε0 hpB hpM).1, (theorem_6' G hG hB hM ε hε0 hpB hpM).2,
    by linarith⟩

end Alimi2026BMG

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Alimi2026BMG in
theorem solution {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (G : BMG A L) (hG : ValidCosts G) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hLAU : IsLAUWith G q) (l₀ : L) (hl₀ : l₀ ≠ G.home)
    (hBM : (univ.filter (fun a => G.isBaker a = false)).card ≤
      (univ.filter (fun a => G.isBaker a = true)).card) :
    (∃ s : A → L, IsPNE G s ∧ welfare G s =
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q)) ∧
    ∀ s : A → L, IsPNE G s → welfare G s ≤
      (((min (univ.filter (fun a => G.isBaker a = true)).card
        ⌊((univ.filter (fun a => G.isBaker a = false)).card : ℝ) / q⌋₊ : ℕ) : ℝ) +
        ((univ.filter (fun a => G.isBaker a = false)).card : ℝ)) * (1 - q) := by
  apply Alimi2026BMG.lemma_5_arch <;> assumption
