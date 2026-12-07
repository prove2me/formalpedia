-- Prove2me | solution 1 for MatroidOptGame.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:23:59.793663+00:00
-- url     : https://prove2.me/submissions/058d2585-344d-464f-b364-9ce94516ff83

import Mathlib
import Definitions.hex_0b.hex_00.Def_MatroidOptGame_IsMinWeightBase

/-!
Proof outline (Jahn–Koolyk–Ostrovsky–Rabani–Schulman, Lemma 3).
Take `N := Matroid.ofIsBaseOfFinite` on `M.E` whose bases are the minimum-weight bases.
Exchange: for min-weight bases `B₁, B₂` and `e ∈ B₁ \ B₂`, let `C` be the fundamental circuit
of `e` in `B₂`. Since `e ∉ cl(B₁ - e)`, some `f ∈ C - e` lies outside `cl(B₁ - e)`; then
`f ∈ B₂ \ B₁`, and both `B₁ - e + f` and `B₂ - f + e` are bases. Minimality of both gives
`w f ≥ w e` and `w e ≥ w f`, so `B₁ - e + f` has the minimum weight.
-/

open MatroidOptGame

theorem solution {α : Type*} [Fintype α] (M : Matroid α) (w : α → ℕ) :
    ∃ N : Matroid α, N.E = M.E ∧
      ∀ S : Set α, N.Indep S ↔ ∃ B : Finset α, IsMinWeightBase M w B ∧ S ⊆ (B : Set α) := by
  classical
  -- symmetric exchange for bases of `M`
  have strong : ∀ B₁ B₂ : Finset α, M.IsBase (B₁ : Set α) → M.IsBase (B₂ : Set α) →
      ∀ e ∈ B₁, e ∉ B₂ → ∃ f ∈ B₂, f ∉ B₁ ∧
        M.IsBase (insert f ((B₁ : Set α) \ {e})) ∧ M.IsBase (insert e ((B₂ : Set α) \ {f})) := by
    intro B₁ B₂ h₁ h₂ e he1 he2
    have heE : e ∈ M.E := h₁.subset_ground he1
    have hC := h₂.fundCircuit_isCircuit heE he2
    have hecl : e ∉ M.closure ((B₁ : Set α) \ {e}) :=
      h₁.indep.notMem_closure_sdiff_of_mem he1
    have hex : ∃ f ∈ M.fundCircuit e (B₂ : Set α), f ≠ e ∧
        f ∉ M.closure ((B₁ : Set α) \ {e}) := by
      by_contra hcon
      push Not at hcon
      apply hecl
      have hsub : M.fundCircuit e (B₂ : Set α) \ {e} ⊆ M.closure ((B₁ : Set α) \ {e}) :=
        fun x hx => hcon x hx.1 hx.2
      have := hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e _)
      have h2 := M.closure_subset_closure hsub this
      rwa [M.closure_closure] at h2
    obtain ⟨f, hfC, hfe, hfcl⟩ := hex
    have hfB2 : f ∈ (B₂ : Set α) := by
      have := M.fundCircuit_subset_insert e (B₂ : Set α) hfC
      rcases this with h | h
      · exact absurd h hfe
      · exact h
    have hfB1 : f ∉ (B₁ : Set α) := fun h =>
      hfcl (M.subset_closure _ (h₁.indep.subset Set.sdiff_subset).subset_ground ⟨h, hfe⟩)
    refine ⟨f, hfB2, hfB1, ?_, ?_⟩
    · apply h₁.exchange_isBase_of_indep hfB1
      rw [(h₁.indep.subset Set.sdiff_subset).insert_indep_iff]
      exact Or.inl ⟨h₂.subset_ground hfB2, hfcl⟩
    · have hI := (h₂.indep.mem_fundCircuit_iff (by rw [h₂.closure_eq]; exact heE) he2).1 hfC
      have heq : insert e ((B₂ : Set α) \ {f}) = insert e (B₂ : Set α) \ {f} :=
        Set.insert_sdiff_singleton_comm hfe.symm _
      rw [heq]
      exact h₂.exchange_isBase_of_indep' hfB2 he2 hI
  have wex : ∀ (B : Finset α) (e f : α), e ∈ B → f ∉ B →
      weight w (insert f (B.erase e)) + w e = weight w B + w f := by
    intro B e f he hf
    unfold weight
    rw [Finset.sum_insert (fun h => hf (Finset.mem_of_mem_erase h)), ← Finset.add_sum_erase _ _ he]
    ring
  let P : Set α → Prop := fun S => ∃ B : Finset α, IsMinWeightBase M w B ∧ (B : Set α) = S
  have hex : ∃ S, P S := by
    obtain ⟨B₀, hB₀⟩ := M.exists_isBase
    have hne : (Finset.univ.filter (fun B : Finset α => M.IsBase (B : Set α))).Nonempty :=
      ⟨B₀.toFinset, by simpa using hB₀⟩
    obtain ⟨B, hBm, hmin⟩ := Finset.exists_min_image _ (weight w) hne
    refine ⟨B, B, ⟨by simpa using hBm, fun B' hB' => hmin B' (by simpa using hB')⟩, rfl⟩
  have hexch : Matroid.ExchangeProperty P := by
    rintro X Y ⟨B₁, ⟨h₁, m₁⟩, rfl⟩ ⟨B₂, ⟨h₂, m₂⟩, rfl⟩ e ⟨he1, he2⟩
    obtain ⟨f, hf2, hf1, hb1, hb2⟩ := strong B₁ B₂ h₁ h₂ e he1 he2
    have c1 : ((insert f (B₁.erase e) : Finset α) : Set α) = insert f ((B₁ : Set α) \ {e}) := by
      push_cast; rfl
    have c2 : ((insert e (B₂.erase f) : Finset α) : Set α) = insert e ((B₂ : Set α) \ {f}) := by
      push_cast; rfl
    have w1 := wex B₁ e f he1 hf1
    have w2 := wex B₂ f e hf2 he2
    have l1 := m₁ _ (c1 ▸ hb1)
    have l2 := m₂ _ (c2 ▸ hb2)
    refine ⟨f, ⟨hf2, hf1⟩, insert f (B₁.erase e), ⟨c1 ▸ hb1, fun B' hB' => ?_⟩, c1⟩
    have := m₁ B' hB'
    omega
  have hground : ∀ S, P S → S ⊆ M.E := by
    rintro S ⟨B, ⟨hB, -⟩, rfl⟩
    exact hB.subset_ground
  refine ⟨Matroid.ofIsBaseOfFinite M.ground_finite P hex hexch hground, rfl, fun S => ?_⟩
  rw [Matroid.indep_iff]
  simp only [Matroid.ofIsBaseOfFinite_isBase, P]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hS⟩
    exact ⟨B, hB, hS⟩
  · rintro ⟨B, hB, hS⟩
    exact ⟨B, ⟨B, hB, rfl⟩, hS⟩
