-- Prove2me | solution 1 for ProperEqExtensive.L54G.test_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:28:38.971106+00:00
-- url     : https://prove2.me/submissions/712ced09-1ac3-485b-b36e-64f213c7fc76

import Mathlib
import Definitions.hex_df.hex_a1.Def_ProperEqExtensive_L54G

noncomputable section


open Classical

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega

theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)

theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)

theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih

theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this
end L41a
end ProperEqExtensive

open Classical

namespace ProperEqExtensive
namespace T54

open L41a PPADRed L54G

variable (T : TFDP)

theorem t54_actL_mem {j : Fin T.k} {a : Fin T.m} : a ∈ actL T j ↔ T.dec a = some j := by
  simp [actL]

theorem t54_act0_mem (j : Fin T.k) : T.dec (act0 T j) = some j := by
  obtain ⟨σ, hσ⟩ := T.actions_nonempty j
  have hσm : σ ∈ actL T j := (t54_actL_mem T).2 hσ
  unfold act0
  cases h : actL T j with
  | nil => rw [h] at hσm; simp at hσm
  | cons a l =>
    have : a ∈ actL T j := by rw [h]; simp
    simpa using (t54_actL_mem T).1 this

def Ch (ρ τ : Fin T.m) : Prop := ∀ τ', T.Anc τ' τ → ∀ j, T.dec τ' = some j →
  (T.Anc τ' ρ ∨ ((∀ b, T.dec b = some j → ¬ T.Anc b ρ) ∧ τ' = act0 T j))

theorem t54_canon_eq (ρ τ : Fin T.m) : canon T ρ τ = if Ch T ρ τ then 1 else 0 := by
  have e : (∀ τ' ∈ ancL T τ, ∀ j, T.dec τ' = some j →
      (τ' ∈ ancL T ρ ∨ ((∀ b ∈ actL T j, b ∉ ancL T ρ) ∧ τ' = act0 T j))) ↔ Ch T ρ τ := by
    simp only [ancL, actL, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Ch]
  unfold canon
  by_cases h : Ch T ρ τ
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]

theorem t54_ch_root (ρ : Fin T.m) : Ch T ρ T.root := by
  intro τ' h j hj
  have := l41a_anc_root' T h
  subst this
  rw [(T.dec_eq_none_iff T.root).2 rfl] at hj
  cases hj

theorem t54_ch_of_anc {ρ τ : Fin T.m} (h : T.Anc τ ρ) : Ch T ρ τ :=
  fun _ h' _ _ => Or.inl (h'.trans h)

theorem t54_ch_step {ρ τ : Fin T.m} {j : Fin T.k} (hτ : T.dec τ = some j) :
    Ch T ρ τ ↔ Ch T ρ (T.parent j) ∧
      (T.Anc τ ρ ∨ ((∀ b, T.dec b = some j → ¬ T.Anc b ρ) ∧ τ = act0 T j)) := by
  constructor
  · intro h
    exact ⟨fun τ' h' j' hj' => h τ' ((l41a_anc_child T hτ).2 (Or.inr h')) j' hj',
      h τ Relation.ReflTransGen.refl j hτ⟩
  · rintro ⟨h1, h2⟩ τ' h' j' hj'
    rcases (l41a_anc_child T hτ).1 h' with h3 | h3
    · subst h3; rw [hτ] at hj'; cases hj'; exact h2
    · exact h1 τ' h3 j' hj'

def kd (ρ : Fin T.m) : ℝ := ∑ j, if T.parent j = ρ then (1 : ℝ) else 0

def kap (x : Fin T.m → ℝ) (ρ : Fin T.m) : ℝ := x ρ * (1 - kd T ρ)

theorem t54_inner (x : Fin T.m → ℝ) (τ σ : Fin T.m) :
    (∑ j, if T.dec σ = some j ∧ T.Anc τ (T.parent j) then x σ else 0) =
      if T.Anc τ σ ∧ σ ≠ τ then x σ else 0 := by
  cases hσ : T.dec σ with
  | none =>
    have hr := (T.dec_eq_none_iff σ).1 hσ
    rw [if_neg]
    · simp
    · rintro ⟨h1, h2⟩
      subst hr
      exact h2 (l41a_anc_root' T h1).symm
  | some j0 =>
    rw [Finset.sum_eq_single j0 (fun j _ hj => if_neg (fun h => hj (Option.some_injective _ h.1).symm))
      (fun h => absurd (Finset.mem_univ _) h)]
    have hiff : (some j0 = some j0 ∧ T.Anc τ (T.parent j0)) ↔ (T.Anc τ σ ∧ σ ≠ τ) := by
      rw [l41a_anc_child T hσ]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨Or.inr h, ?_⟩
        intro he
        subst he
        exact l41a_not_anc_parent T ((l41a_mem_acts T).2 hσ) h
      · rintro ⟨h | h, hne⟩
        · exact absurd h.symm hne
        · exact ⟨rfl, h⟩
    by_cases h : T.Anc τ σ ∧ σ ≠ τ
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem t54_sub (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (τ : Fin T.m) :
    ∑ ρ, (if T.Anc τ ρ then kap T x ρ else 0) = x τ := by
  have hA : ∑ ρ, (if T.Anc τ ρ then x ρ * kd T ρ else 0) =
      ∑ σ, (if T.Anc τ σ ∧ σ ≠ τ then x σ else 0) := by
    calc ∑ ρ, (if T.Anc τ ρ then x ρ * kd T ρ else 0)
        = ∑ ρ, ∑ j, (if T.parent j = ρ then (if T.Anc τ ρ then x ρ else 0) else 0) := by
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          unfold kd
          by_cases h : T.Anc τ ρ
          · simp only [if_pos h, Finset.mul_sum, mul_ite, mul_one, mul_zero]
          · simp [h]
      _ = ∑ j, ∑ ρ, (if T.parent j = ρ then (if T.Anc τ ρ then x ρ else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ j, (if T.Anc τ (T.parent j) then x (T.parent j) else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_ite_eq]
          simp
      _ = ∑ j, ∑ σ, (if T.dec σ = some j ∧ T.Anc τ (T.parent j) then x σ else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hx.2.1 j]
          unfold TFDP.acts
          rw [Finset.sum_filter]
          by_cases h : T.Anc τ (T.parent j) <;> simp [h]
      _ = ∑ σ, ∑ j, (if T.dec σ = some j ∧ T.Anc τ (T.parent j) then x σ else 0) :=
          Finset.sum_comm
      _ = ∑ σ, (if T.Anc τ σ ∧ σ ≠ τ then x σ else 0) :=
          Finset.sum_congr rfl (fun σ _ => t54_inner T x τ σ)
  have e : ∀ ρ, (if T.Anc τ ρ then kap T x ρ else 0) =
      (if T.Anc τ ρ then x ρ else 0) - (if T.Anc τ ρ then x ρ * kd T ρ else 0) := by
    intro ρ; unfold kap; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun ρ _ => e ρ), Finset.sum_sub_distrib, hA, ← Finset.sum_sub_distrib]
  have e2 : ∀ σ, (if T.Anc τ σ then x σ else 0) - (if T.Anc τ σ ∧ σ ≠ τ then x σ else 0) =
      if τ = σ then x σ else 0 := by
    intro σ
    by_cases h : τ = σ
    · subst h
      have hr : T.Anc τ τ := Relation.ReflTransGen.refl
      rw [if_pos hr, if_neg (fun h => h.2 rfl), if_pos rfl]; ring
    · rw [if_neg h]
      by_cases h2 : T.Anc τ σ
      · rw [if_pos h2, if_pos ⟨h2, Ne.symm h⟩]; ring
      · rw [if_neg h2, if_neg (fun h' => h2 h'.1)]; ring
  rw [Finset.sum_congr rfl (fun σ _ => e2 σ), Finset.sum_ite_eq]
  simp

theorem t54_ite_split {P A B : Prop} [Decidable P] [Decidable A] [Decidable B] (c : ℝ) (h : P ↔ A ∨ B) (hab : ¬ (A ∧ B)) :
    (if P then c else 0) = (if A then c else 0) + (if B then c else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

theorem t54_ite_sub {A B : Prop} [Decidable A] [Decidable B] (c : ℝ) (h : B → A) :
    (if A ∧ ¬ B then c else 0) = (if A then c else 0) - (if B then c else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

theorem t54_disj (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (j : Fin T.k) :
    ∑ ρ, (if ∃ b, T.dec b = some j ∧ T.Anc b ρ then kap T x ρ else 0) = x (T.parent j) := by
  have e : ∀ ρ, (if ∃ b, T.dec b = some j ∧ T.Anc b ρ then kap T x ρ else 0) =
      ∑ b, (if T.dec b = some j ∧ T.Anc b ρ then kap T x ρ else 0) := by
    intro ρ
    by_cases h : ∃ b, T.dec b = some j ∧ T.Anc b ρ
    · obtain ⟨b0, hb0, hb0'⟩ := h
      rw [if_pos ⟨b0, hb0, hb0'⟩, Finset.sum_eq_single b0, if_pos ⟨hb0, hb0'⟩]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hb (l41a_act_unique T ((l41a_mem_acts T).2 h1) ((l41a_mem_acts T).2 hb0) h2 hb0')
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h ⟨b, h1, h2⟩
  rw [Finset.sum_congr rfl (fun ρ _ => e ρ), Finset.sum_comm, hx.2.1 j]
  unfold TFDP.acts
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : T.dec b = some j
  · rw [if_pos hb, ← t54_sub T x hx b]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    by_cases h : T.Anc b ρ
    · rw [if_pos ⟨hb, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro ρ _
    rw [if_neg (fun h' => hb h'.1)]

def Wf (x : Fin T.m → ℝ) (j : Fin T.k) : ℝ :=
  ∑ ρ, if T.Anc (T.parent j) ρ ∧ ¬ (∃ b, T.dec b = some j ∧ T.Anc b ρ) then kap T x ρ else 0

theorem t54_W (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (j : Fin T.k) : Wf T x j = 0 := by
  unfold Wf
  have hE : ∀ ρ, (∃ b, T.dec b = some j ∧ T.Anc b ρ) → T.Anc (T.parent j) ρ := by
    rintro ρ ⟨b, hb, hb'⟩
    exact ((l41a_anc_child T hb).2 (Or.inr Relation.ReflTransGen.refl)).trans hb'
  rw [Finset.sum_congr rfl (fun ρ _ => t54_ite_sub (kap T x ρ) (hE ρ)), Finset.sum_sub_distrib,
    t54_sub T x hx, t54_disj T x hx]
  ring

def Zf (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  ∑ ρ, if ¬ T.Anc τ ρ ∧ Ch T ρ τ then kap T x ρ else 0

theorem t54_Z (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (τ : Fin T.m) : Zf T x τ = 0 := by
  match hτ : T.dec τ with
  | none =>
    have hr := (T.dec_eq_none_iff τ).1 hτ
    unfold Zf
    apply Finset.sum_eq_zero
    intro ρ _
    rw [if_neg]
    rintro ⟨h, -⟩
    apply h
    rw [hr]
    exact l41a_anc_root T ρ
  | some j =>
    have ih := t54_Z x hx (T.parent j)
    have hpτ : T.Anc (T.parent j) τ := (l41a_anc_child T hτ).2 (Or.inr Relation.ReflTransGen.refl)
    by_cases h0 : τ = act0 T j
    · have e : ∀ ρ, (if ¬ T.Anc τ ρ ∧ Ch T ρ τ then kap T x ρ else 0) =
          (if ¬ T.Anc (T.parent j) ρ ∧ Ch T ρ (T.parent j) then kap T x ρ else 0) +
          (if T.Anc (T.parent j) ρ ∧ ¬ (∃ b, T.dec b = some j ∧ T.Anc b ρ) then kap T x ρ else 0) := by
        intro ρ
        apply t54_ite_split
        · rw [t54_ch_step T hτ]
          constructor
          · rintro ⟨hn, hc, hc'⟩
            have hnb : ¬ ∃ b, T.dec b = some j ∧ T.Anc b ρ := by
              rintro ⟨b, hb, hb'⟩
              rcases hc' with h | ⟨h, -⟩
              · exact hn h
              · exact h b hb hb'
            by_cases hp : T.Anc (T.parent j) ρ
            · exact Or.inr ⟨hp, hnb⟩
            · exact Or.inl ⟨hp, hc⟩
          · rintro (⟨hp, hc⟩ | ⟨hp, hnb⟩)
            · refine ⟨fun h => hp (hpτ.trans h), hc, Or.inr ⟨?_, h0⟩⟩
              intro b hb hb'
              exact hp (((l41a_anc_child T hb).2 (Or.inr Relation.ReflTransGen.refl)).trans hb')
            · refine ⟨fun h => hnb ⟨τ, hτ, h⟩, t54_ch_of_anc T hp, Or.inr ⟨?_, h0⟩⟩
              intro b hb hb'
              exact hnb ⟨b, hb, hb'⟩
        · rintro ⟨⟨h1, -⟩, h2, -⟩
          exact h1 h2
      unfold Zf
      rw [Finset.sum_congr rfl (fun ρ _ => e ρ), Finset.sum_add_distrib]
      have := t54_W T x hx j
      unfold Wf at this
      unfold Zf at ih
      rw [ih, this]
      ring
    · unfold Zf
      apply Finset.sum_eq_zero
      intro ρ _
      rw [if_neg]
      rintro ⟨hn, hc⟩
      rcases ((t54_ch_step T hτ).1 hc).2 with h | ⟨-, h⟩
      · exact hn h
      · exact h0 h
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j hτ

theorem t54_span (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (τ : Fin T.m) :
    ∑ ρ, kap T x ρ * (canon T ρ τ : ℝ) = x τ := by
  have e : ∀ ρ, kap T x ρ * (canon T ρ τ : ℝ) =
      (if T.Anc τ ρ then kap T x ρ else 0) +
      (if ¬ T.Anc τ ρ ∧ Ch T ρ τ then kap T x ρ else 0) := by
    intro ρ
    rw [t54_canon_eq]
    have : (((if Ch T ρ τ then 1 else 0 : ℚ)) : ℝ) = if Ch T ρ τ then 1 else 0 := by
      split_ifs <;> simp
    rw [this, mul_ite, mul_one, mul_zero]
    apply t54_ite_split
    · constructor
      · intro h
        by_cases ha : T.Anc τ ρ
        · exact Or.inl ha
        · exact Or.inr ⟨ha, h⟩
      · rintro (h | ⟨-, h⟩)
        · exact t54_ch_of_anc T h
        · exact h
    · rintro ⟨h1, h2, -⟩; exact h2 h1
  rw [Finset.sum_congr rfl (fun ρ _ => e ρ), Finset.sum_add_distrib, t54_sub T x hx]
  have := t54_Z T x hx τ
  unfold Zf at this
  rw [this, add_zero]

theorem t54_canon_mem (ρ : Fin T.m) : (fun τ => (canon T ρ τ : ℝ)) ∈ T.seqPoly := by
  have hc : ∀ τ, (canon T ρ τ : ℝ) = if Ch T ρ τ then 1 else 0 := by
    intro τ; rw [t54_canon_eq]; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · show (canon T ρ T.root : ℝ) = 1
    rw [hc, if_pos (t54_ch_root T ρ)]
  · intro j
    simp only [hc]
    have hstep : ∀ σ ∈ T.acts j, (if Ch T ρ σ then (1 : ℝ) else 0) =
        if Ch T ρ (T.parent j) ∧
          (T.Anc σ ρ ∨ ((∀ b, T.dec b = some j → ¬ T.Anc b ρ) ∧ σ = act0 T j)) then 1 else 0 := by
      intro σ hσ
      have := t54_ch_step T (ρ := ρ) ((l41a_mem_acts T).1 hσ)
      by_cases h : Ch T ρ σ
      · rw [if_pos h, if_pos (this.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
    rw [Finset.sum_congr rfl hstep]
    by_cases hE : ∃ b, T.dec b = some j ∧ T.Anc b ρ
    · obtain ⟨b0, hb0, hb0'⟩ := hE
      have hb0m : b0 ∈ T.acts j := (l41a_mem_acts T).2 hb0
      rw [Finset.sum_eq_single_of_mem b0 hb0m]
      · by_cases hp : Ch T ρ (T.parent j)
        · rw [if_pos hp, if_pos ⟨hp, Or.inl hb0'⟩]
        · rw [if_neg hp, if_neg (fun h => hp h.1)]
      · intro σ hσ hne
        rw [if_neg]
        rintro ⟨-, h | ⟨h, -⟩⟩
        · exact hne (l41a_act_unique T hσ hb0m h hb0')
        · exact h b0 hb0 hb0'
    · have hm : act0 T j ∈ T.acts j := (l41a_mem_acts T).2 (t54_act0_mem T j)
      have hnb : ∀ b, T.dec b = some j → ¬ T.Anc b ρ := fun b hb hb' => hE ⟨b, hb, hb'⟩
      rw [Finset.sum_eq_single_of_mem (act0 T j) hm]
      · by_cases hp : Ch T ρ (T.parent j)
        · rw [if_pos hp, if_pos ⟨hp, Or.inr ⟨hnb, rfl⟩⟩]
        · rw [if_neg hp, if_neg (fun h => hp h.1)]
      · intro σ hσ hne
        rw [if_neg]
        rintro ⟨-, h | ⟨-, h⟩⟩
        · exact hnb σ ((l41a_mem_acts T).1 hσ) h
        · exact hne h
  · intro σ
    show (0 : ℝ) ≤ (canon T ρ σ : ℝ)
    rw [hc]; split_ifs <;> norm_num

end T54
end ProperEqExtensive

open Classical

namespace ProperEqExtensive
namespace T54

open L41a PPADRed L54G

theorem t54_refStrat_mem (T : TFDP) : (fun τ => (refStrat T τ : ℝ)) ∈ T.seqPoly := by
  refine ⟨?_, ?_, ?_⟩
  · show ((refStrat T T.root : ℚ) : ℝ) = 1
    unfold refStrat
    rw [if_pos]; · simp
    intro τ' h j hj
    have := l41a_anc_root' T h
    subst this
    rw [(T.dec_eq_none_iff T.root).2 rfl] at hj
    cases hj
  · intro j
    have key : ∀ σ ∈ T.acts j, (refStrat T σ : ℝ) =
        if σ = act0 T j then (refStrat T (T.parent j) : ℝ) else 0 := by
      intro σ hσ
      have hd := (l41a_mem_acts T).1 hσ
      unfold refStrat
      by_cases hc : ∀ τ', T.Anc τ' (T.parent j) → ∀ j', T.dec τ' = some j' → τ' = act0 T j'
      · rw [if_pos hc]
        by_cases hs : σ = act0 T j
        · rw [if_pos hs, if_pos]
          intro τ' h j' hj'
          rcases (l41a_anc_child T hd).1 h with rfl | h
          · rw [hd] at hj'; cases hj'; exact hs
          · exact hc τ' h j' hj'
        · rw [if_neg hs, if_neg]
          · simp
          intro h
          exact hs (h σ Relation.ReflTransGen.refl j hd)
      · rw [if_neg hc, if_neg]
        · simp
        intro h
        exact hc (fun τ' h' j' hj' => h τ' ((l41a_anc_child T hd).2 (Or.inr h')) j' hj')
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' (T.acts j) (act0 T j),
      if_pos ((l41a_mem_acts T).2 (t54_act0_mem T j))]
  · intro σ
    show (0 : ℝ) ≤ ((refStrat T σ : ℚ) : ℝ)
    unfold refStrat
    split_ifs <;> simp

theorem t54_list_sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem t54_list_sum_neg {α : Type} (l : List α) (f : α → ℝ) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem t54_sum_finRange {n : ℕ} (f : Fin n → ℝ) : ((List.finRange n).map f).sum = ∑ x, f x := by
  rw [Fin.sum_univ_def]

theorem t54_sum_finRange_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) :
    (((List.finRange n).filter (fun x => decide (p x))).map f).sum =
      ∑ x ∈ Finset.univ.filter p, f x := by
  rw [t54_list_sum_filter, Finset.sum_filter, t54_sum_finRange]
  simp

theorem t54_swap {R α ι : Type} [AddCommMonoid R] (l : List α) (s : Finset ι) (f : ι → α → R) :
    ∑ j ∈ s, (l.map (f j)).sum = (l.map (fun t => ∑ j ∈ s, f j t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

theorem t54_flatMap_sum {α β R : Type} [AddCommMonoid R] (l : List α) (g : α → List β) (h : β → R) :
    ((l.flatMap g).map h).sum = (l.map (fun t => ((g t).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem t54_flatMap_sum' {α R : Type} [AddCommMonoid R] (l : List α) (g : α → List R) :
    (l.flatMap g).sum = (l.map (fun t => (g t).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem t54_list_mul_sum {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map (fun t => f t * c)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]

theorem t54_list_mul_sum' {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    c * (l.map f).sum = (l.map (fun t => c * f t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]

theorem t54_sum_map_add {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map f).sum + (l.map g).sum = (l.map (fun t => f t + g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [← ih]; ring

theorem t54_sum_map_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun t => f t - g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [← ih]; ring

variable (Γ : EFG)

def rP : Γ.Profile := fun l τ => (refStrat (Γ.T l) τ : ℝ)

theorem t54_term (i : Fin Γ.n) (x : Γ.Profile) (t : EFGTerm Γ.n Γ.T) (j : Fin Γ.n) (hj : j ≠ i) :
    (t.pay i : ℝ) * ∏ l ∈ Finset.univ.erase i, Function.update (rP Γ) j (x j) l (t.seq l) =
      ((t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l) : ℚ) : ℝ) *
        x j (t.seq j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]
  rw [Function.update_self]
  push_cast
  rw [Finset.prod_congr rfl (fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])]
  simp only [rP]
  ring

theorem t54_ut_eq (i : Fin Γ.n) (x : Γ.Profile) (σ : Fin (Γ.T i).m) :
    utLin Γ i x σ = ∑ j ∈ Finset.univ.erase i, Γ.uvec i (Function.update (rP Γ) j (x j)) σ -
      ((Γ.n : ℝ) - 2) * Γ.uvec i (rP Γ) σ := by
  unfold utLin utConst utTerms EFG.uvec
  rw [t54_flatMap_sum, t54_swap, t54_list_mul_sum', Rat.cast_list_sum, List.map_map,
    t54_sum_map_add, t54_sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [List.map_map, t54_sum_finRange_filter (fun j => j ≠ i), Finset.filter_ne']
  rw [Finset.sum_congr rfl (fun j hj => t54_term Γ i x t j (Finset.ne_of_mem_erase hj))]
  simp only [Function.comp, rP]
  push_cast
  ring

theorem t54_ip_uvec (i : Fin Γ.n) (q : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    ip (Γ.uvec i q) y = Γ.U i (Function.update q i y) := by
  unfold ip EFG.uvec EFG.U
  simp only [t54_list_mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => t54_list_sum_filter _ _ _), t54_swap]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_univ _)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have hp : ∀ l ∈ Finset.univ.erase i, Function.update q i y l (t.seq l) = q l (t.seq l) :=
    fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.prod_congr rfl hp]
  ring

theorem t54_ip_ut (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    ip (utLin Γ i x) y = ∑ j ∈ Finset.univ.erase i,
        Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i y) -
      ((Γ.n : ℝ) - 2) * Γ.U i (Function.update (rP Γ) i y) := by
  have h1 : ip (utLin Γ i x) y = ∑ j ∈ Finset.univ.erase i,
      ip (Γ.uvec i (Function.update (rP Γ) j (x j))) y -
      ((Γ.n : ℝ) - 2) * ip (Γ.uvec i (rP Γ)) y := by
    unfold ip
    simp only [t54_ut_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1]
  simp only [t54_ip_uvec]

theorem t54_upd_mem (p : Γ.Profile) (hp : ∀ l, p l ∈ (Γ.T l).seqPoly) (j : Fin Γ.n)
    (v : Fin (Γ.T j).m → ℝ) (hv : v ∈ (Γ.T j).seqPoly) :
    ∀ l, Function.update p j v l ∈ (Γ.T l).seqPoly := by
  intro l
  by_cases h : l = j
  · subst h; rw [Function.update_self]; exact hv
  · rw [Function.update_of_ne h]; exact hp l

def Bf (i : Fin Γ.n) (A : ∀ j, Fin (Γ.T i).m → Fin (Γ.T j).m → ℝ) (l : Fin Γ.n)
    (a : Fin (Γ.T i).m → ℝ) (c : Fin (Γ.T l).m → ℝ) : ℝ := ∑ σ, ∑ τ, A l σ τ * a σ * c τ

theorem t54_ut_ip (hΓ : Γ.IsPolymatrix) (i : Fin Γ.n) (x : Γ.Profile)
    (hx : ∀ j, x j ∈ (Γ.T j).seqPoly) (y : Fin (Γ.T i).m → ℝ) (hy : y ∈ (Γ.T i).seqPoly) :
    ip (utLin Γ i x) y = ip (Γ.uvec i x) y := by
  have hr : ∀ l, rP Γ l ∈ (Γ.T l).seqPoly := fun l => t54_refStrat_mem (Γ.T l)
  obtain ⟨A, hA⟩ := hΓ i
  set E := Finset.univ.erase i with hE
  have hU : ∀ p : Γ.Profile, (∀ l, p l ∈ (Γ.T l).seqPoly) →
      Γ.U i p = ∑ l ∈ E, Bf Γ i A l (p i) (p l) := by
    intro p hp
    rw [hA p hp]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold Bf; rfl
  rw [t54_ip_ut, t54_ip_uvec]
  rw [hU _ (t54_upd_mem Γ x hx i y hy), hU _ (t54_upd_mem Γ _ hr i y hy)]
  have hj : ∀ j ∈ E, Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i y) =
      ∑ l ∈ E, Bf Γ i A l y (rP Γ l) + (Bf Γ i A j y (x j) - Bf Γ i A j y (rP Γ j)) := by
    intro j hjE
    rw [hU _ (t54_upd_mem Γ _ (t54_upd_mem Γ _ hr j (x j) (hx j)) i y hy), Function.update_self]
    have e : ∀ l ∈ E, Bf Γ i A l y (Function.update (Function.update (rP Γ) j (x j)) i y l) =
        Bf Γ i A l y (rP Γ l) + if l = j then Bf Γ i A j y (x j) - Bf Γ i A j y (rP Γ j) else 0 := by
      intro l hl
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      rw [Function.update_of_ne hli]
      by_cases hlj : l = j
      · subst hlj; rw [Function.update_self, if_pos rfl]; ring
      · rw [Function.update_of_ne hlj, if_neg hlj]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' E j, if_pos hjE]
  rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_sub_distrib]
  have hc : (E.card : ℝ) = (Γ.n : ℝ) - 1 := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ Γ.n := Nat.one_le_iff_ne_zero.2 (fun h => by have := i.2; omega)
    push_cast [Nat.cast_sub this]; ring
  have e2 : ∀ l ∈ E, Bf Γ i A l y (Function.update x i y l) = Bf Γ i A l y (x l) :=
    fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have e3 : ∀ l ∈ E, Bf Γ i A l y (Function.update (rP Γ) i y l) = Bf Γ i A l y (rP Γ l) :=
    fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Function.update_self, Function.update_self, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    nsmul_eq_mul, hc]
  ring

end T54
end ProperEqExtensive

open Classical

namespace ProperEqExtensive
namespace T54

open L41a PPADRed L54G

variable (Γ : EFG)

def Dval (i : Fin Γ.n) (x : Γ.Profile) : ℝ :=
  ((dTerms Γ i).map (fun a => (a.1 : ℝ) * ∏ p, x p (a.2 p))).sum

def DQ (i : Fin Γ.n) (r : ∀ p, Fin (Γ.T p).m) : ℚ :=
  ((dTerms Γ i).map (fun a => a.1 * ∏ p, canon (Γ.T p) (r p) (a.2 p))).sum

def cP (r : ∀ p, Fin (Γ.T p).m) : Γ.Profile := fun p τ => (canon (Γ.T p) (r p) τ : ℝ)

theorem t54_mom (T : TFDP) (σ τ : Fin T.m) : mom T σ τ = ∑ ρ, canon T ρ σ * canon T ρ τ := by
  unfold mom; rw [Fin.sum_univ_def]

theorem t54_sqsum {α ι : Type} [Fintype ι] (l : List α) (F : ι → α → ℚ) :
    (l.flatMap (fun a => l.map (fun b => ∑ r, F r a * F r b))).sum =
      ∑ r, ((l.map (F r)).sum) ^ 2 := by
  rw [t54_flatMap_sum']
  have e : ∀ a, (l.map (fun b => ∑ r, F r a * F r b)).sum = ∑ r, F r a * (l.map (F r)).sum := by
    intro a
    rw [← t54_swap]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [List.sum_map_mul_left]
  simp only [e]
  rw [← t54_swap]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [List.sum_map_mul_right, sq]

theorem t54_testSum (i : Fin Γ.n) : testSum Γ i = ∑ r, (DQ Γ i r) ^ 2 := by
  unfold testSum DQ
  have e : ∀ a b : ℚ × (∀ p, Fin (Γ.T p).m), a.1 * b.1 * ∏ p, mom (Γ.T p) (a.2 p) (b.2 p) =
      ∑ r : (∀ p, Fin (Γ.T p).m), (a.1 * ∏ p, canon (Γ.T p) (r p) (a.2 p)) *
        (b.1 * ∏ p, canon (Γ.T p) (r p) (b.2 p)) := by
    intro a b
    simp only [t54_mom]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.prod_mul_distrib]; ring
  simp only [e]
  exact t54_sqsum _ (fun (r : ∀ p, Fin (Γ.T p).m) (a : ℚ × (∀ p, Fin (Γ.T p).m)) =>
    a.1 * ∏ p, canon (Γ.T p) (r p) (a.2 p))

theorem t54_DQ_cast (i : Fin Γ.n) (r : ∀ p, Fin (Γ.T p).m) :
    (DQ Γ i r : ℝ) = Dval Γ i (cP Γ r) := by
  unfold DQ Dval cP
  rw [Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp

theorem t54_D3 (i : Fin Γ.n) (x : Γ.Profile) (hroot : ∀ p, x p (Γ.T p).root = 1)
    (t : EFGTerm Γ.n Γ.T) (j : Fin Γ.n) (hji : j ≠ i) :
    ((-(t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l)) : ℚ) : ℝ) *
      ∏ p, x p (Function.update (Function.update (rootSeq Γ) i (t.seq i)) j (t.seq j) p) =
    -((t.pay i : ℝ) * ∏ l, Function.update (Function.update (rP Γ) j (x j)) i (x i) l (t.seq l)) := by
  have hjE : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
  have h1 : ∏ p, x p (Function.update (Function.update (rootSeq Γ) i (t.seq i)) j (t.seq j) p) =
      x i (t.seq i) * x j (t.seq j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hjE,
      Finset.prod_eq_one, Function.update_of_ne (Ne.symm hji), Function.update_self,
      Function.update_self]
    · ring
    · intro p hp
      have hpj : p ≠ j := Finset.ne_of_mem_erase hp
      have hpi : p ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      rw [Function.update_of_ne hpj, Function.update_of_ne hpi]
      exact hroot p
  have h2 : ∏ l, Function.update (Function.update (rP Γ) j (x j)) i (x i) l (t.seq l) =
      x i (t.seq i) * (x j (t.seq j) *
        ∏ l ∈ (Finset.univ.erase i).erase j, (refStrat (Γ.T l) (t.seq l) : ℝ)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hjE,
      Function.update_self, Function.update_of_ne hji, Function.update_self]
    congr 2
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpj : p ≠ j := Finset.ne_of_mem_erase hp
    have hpi : p ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    rw [Function.update_of_ne hpi, Function.update_of_ne hpj]
    rfl
  rw [h1, h2]
  push_cast
  ring

theorem t54_D (i : Fin Γ.n) (x : Γ.Profile) (hroot : ∀ p, x p (Γ.T p).root = 1) :
    Dval Γ i x = Γ.U i x + ((Γ.n : ℝ) - 2) * Γ.U i (Function.update (rP Γ) i (x i)) -
      ∑ j ∈ Finset.univ.erase i, Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i (x i)) := by
  have hprod1 : ∀ s : Fin (Γ.T i).m, ∏ p, x p (Function.update (rootSeq Γ) i s p) = x i s := by
    intro s
    rw [Fintype.prod_eq_single i]
    · rw [Function.update_self]
    · intro p hp
      rw [Function.update_of_ne hp]
      exact hroot p
  have fin : ∀ A B C : ℝ, A = Γ.U i x →
      B = ((Γ.n : ℝ) - 2) * Γ.U i (Function.update (rP Γ) i (x i)) →
      C = -∑ j ∈ Finset.univ.erase i,
        Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i (x i)) →
      A + B + C = Γ.U i x + ((Γ.n : ℝ) - 2) * Γ.U i (Function.update (rP Γ) i (x i)) -
        ∑ j ∈ Finset.univ.erase i,
          Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i (x i)) := by
    intro A B C hA hB hC; rw [hA, hB, hC]; ring
  unfold Dval dTerms
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
  refine fin _ _ _ ?_ ?_ ?_
  · rw [List.map_map]
    rfl
  · rw [List.map_map]
    unfold EFG.U
    rw [t54_list_mul_sum']
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    rw [hprod1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hp : ∏ l ∈ Finset.univ.erase i, Function.update (rP Γ) i (x i) l (t.seq l) =
        ∏ l ∈ Finset.univ.erase i, (refStrat (Γ.T l) (t.seq l) : ℝ) :=
      Finset.prod_congr rfl (fun l hl => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]; rfl)
    rw [hp]
    push_cast
    ring
  · rw [t54_flatMap_sum]
    unfold EFG.U
    rw [t54_swap, ← t54_list_sum_neg]
    congr 1
    apply List.map_congr_left
    intro t _
    rw [List.map_map, t54_sum_finRange_filter (fun j => j ≠ i), Finset.filter_ne',
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [Function.comp_apply]
    exact t54_D3 Γ i x hroot t j (Finset.ne_of_mem_erase hj)

theorem t54_key (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ)
    (hroot : ∀ p, Function.update x i y p (Γ.T p).root = 1) :
    Dval Γ i (Function.update x i y) = ip (Γ.uvec i x) y - ip (utLin Γ i x) y := by
  rw [t54_D Γ i _ hroot, t54_ip_uvec, t54_ip_ut]
  simp only [Function.update_self]
  have e : ∀ j ∈ Finset.univ.erase i,
      Γ.U i (Function.update (Function.update (rP Γ) j (Function.update x i y j)) i y) =
      Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i y) := by
    intro j hj; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl e]
  ring

theorem t54_multilin (i : Fin Γ.n) (x : Γ.Profile) (K : ∀ p, Fin (Γ.T p).m → ℝ)
    (hx : ∀ p τ, x p τ = ∑ ρ, K p ρ * (canon (Γ.T p) ρ τ : ℝ)) :
    Dval Γ i x = ∑ r : (∀ p, Fin (Γ.T p).m), (∏ p, K p (r p)) * Dval Γ i (cP Γ r) := by
  unfold Dval
  have e : ∀ a : ℚ × (∀ p, Fin (Γ.T p).m), (a.1 : ℝ) * ∏ p, x p (a.2 p) =
      ∑ r : (∀ p, Fin (Γ.T p).m), (∏ p, K p (r p)) * ((a.1 : ℝ) * ∏ p, cP Γ r p (a.2 p)) := by
    intro a
    rw [Finset.prod_congr rfl (fun p _ => hx p (a.2 p)), Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.prod_mul_distrib]
    simp only [cP]
    ring
  simp only [e]
  rw [← t54_swap]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [List.sum_map_mul_left]

theorem t54_sound (h : polyTest Γ = true) : LinExact Γ := by
  have hD : ∀ i r, Dval Γ i (cP Γ r) = 0 := by
    intro i r
    have hi : testSum Γ i = 0 := by
      unfold polyTest at h
      exact (decide_eq_true_iff.1 h) i
    rw [t54_testSum] at hi
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (DQ Γ i r))).1 hi r
      (Finset.mem_univ _)
    rw [← t54_DQ_cast, (pow_eq_zero_iff two_ne_zero).1 h0]
    simp
  intro i x hx y hy
  have hz := t54_upd_mem Γ x hx i y hy
  have h0 : Dval Γ i (Function.update x i y) = 0 := by
    rw [t54_multilin Γ i (Function.update x i y) (fun p => kap (Γ.T p) (Function.update x i y p))
      (fun p τ => (t54_span (Γ.T p) _ (hz p) τ).symm)]
    apply Finset.sum_eq_zero
    intro r _
    rw [hD, mul_zero]
  have := t54_key Γ i x y (fun p => (hz p).1)
  linarith

theorem t54_complete (h : Γ.IsPolymatrix) : polyTest Γ = true := by
  unfold polyTest
  rw [decide_eq_true_iff]
  intro i
  rw [t54_testSum]
  apply Finset.sum_eq_zero
  intro r _
  have hc : ∀ p, cP Γ r p ∈ (Γ.T p).seqPoly := fun p => t54_canon_mem (Γ.T p) (r p)
  have h1 := t54_key Γ i (cP Γ r) (cP Γ r i)
    (fun p => by rw [Function.update_eq_self]; exact (hc p).1)
  rw [Function.update_eq_self, t54_ut_ip Γ h i _ hc _ (hc i), sub_self, ← t54_DQ_cast] at h1
  have h2 : DQ Γ i r = 0 := by exact_mod_cast h1
  rw [h2]
  ring

end T54
end ProperEqExtensive

theorem solution (Γ : ProperEqExtensive.EFG) (h : ProperEqExtensive.L54G.polyTest Γ = true) :
    ProperEqExtensive.L54G.LinExact Γ := ProperEqExtensive.T54.t54_sound Γ h

end
