-- Prove2me | solution 1 for HousingImprove.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:23:00.427623+00:00
-- url     : https://prove2.me/submissions/7a0c5e9a-4d5b-44f0-94ee-3b5e854547a0

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Theorems.hex_91.hex_5f.Thm_HousingImprove_proposition_2

open HousingImprove

universe u

private lemma step_R_subset {N : Type u} {H' : Market N} {p : N} {Q : Set N}
    {s₁ s₂ : HMState Q} (h : HMStep H' p Q s₁ s₂) :
    s₁.R ⊆ s₂.R := by
  cases h with
  | step2a => exact Set.Subset.rfl
  | step2b => exact Set.Subset.rfl
  | step3 u _ _ _ _ _ _ => exact Set.subset_insert u s₁.R

private lemma reach_R_subset {N : Type u} {H' : Market N} {p : N} {Q : Set N}
    {s₁ s₂ : HMState Q} (h : Relation.ReflTransGen (HMStep H' p Q) s₁ s₂) :
    s₁.R ⊆ s₂.R := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih => exact Set.Subset.trans ih (step_R_subset hstep)

private lemma exists_step_adding_R {N : Type u} {H' : Market N} {p : N} {Q : Set N}
    {s₀ s : HMState Q} (h : Relation.ReflTransGen (HMStep H' p Q) s₀ s)
    {b : Tilde Q} (hb0 : b ∉ s₀.R) (hbs : b ∈ s.R) :
    ∃ s₁ s₂ : HMState Q,
      Relation.ReflTransGen (HMStep H' p Q) s₀ s₁ ∧
      HMStep H' p Q s₁ s₂ ∧
      Relation.ReflTransGen (HMStep H' p Q) s₂ s ∧
      b ∉ s₁.R ∧ b ∈ s₂.R := by
  induction h with
  | refl => exact absurd hbs hb0
  | tail h₁ hstep ih =>
    rename_i s' s''
    by_cases hb' : b ∈ s'.R
    · obtain ⟨s₁, s₂, h01, h12, h2', hb1, hb2⟩ := ih hb'
      exact ⟨s₁, s₂, h01, h12, Relation.ReflTransGen.tail h2' hstep, hb1, hb2⟩
    · exact ⟨s', s'', h₁, hstep, Relation.ReflTransGen.refl, hb', hbs⟩

theorem solution {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) (s : HMState Q) (hs : HMReachable H' X p Q s) (hT : s.IsTerminal) :
    ¬ ∃ a b c, (tildeMarket H' p Q).Acceptable a b ∧ a ∉ s.R ∧ b ∈ s.R ∧ s.Y a = some c ∧
      (tildeMarket H' p Q).lt a c b := by
  rintro ⟨a, b, c, hacc, haR, hbR, hYa, hlt⟩
  have hb0 : b ∉ (hmInit X Q).R := by simp [hmInit]
  obtain ⟨s₁, s₂, hs₁, hstep, hs₂s, hb1, hb2⟩ := exists_step_adding_R hs hb0 hbR
  cases hstep with
  | step2a => exact hb1 hb2
  | step2b => exact hb1 hb2
  | step3 u u' hne hnoaug huU huV hYu =>
    have hbu : b = u := by
      rcases Set.mem_insert_iff.mp hb2 with rfl | hbR1
      · rfl
      · exact absurd hbR1 hb1
    subst hbu
    have hs₁s : Relation.ReflTransGen (HMStep H' p Q) s₁ s :=
      Relation.ReflTransGen.head (HMStep.step3 s₁ b u' hne hnoaug huU huV hYu) hs₂s
    have ha1 : a ∈ s₁.alive := fun hR => haR (reach_R_subset hs₁s hR)
    have hb1' : b ∈ s₁.alive := hb1
    have haug : s₁.Aug H' p a b := by
      refine ⟨ha1, hb1', hacc, ?_⟩
      cases hYa1 : s₁.Y a with
      | none =>
        exact Or.inl ⟨⟨ha1, hYa1⟩, fun hab => haR (hab ▸ hbR)⟩
      | some c₁ =>
        have hprop := proposition_2 H H' p X hX hH Q hQ s₁ s hs₁ hs₁s a haR c₁ c hYa1 hYa
        rcases hprop with rfl | hlt1
        · exact Or.inr ⟨c₁, rfl, hlt⟩
        · exact Or.inr ⟨c₁, rfl, ((tildeMarket H' p Q).isStrictOrder a).trans c₁ c b hlt1 hlt⟩
    exact hnoaug a b huU haug
