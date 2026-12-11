-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.embedding_strong
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:12.160892+00:00
-- url     : https://prove2.me/submissions/d58b8373-720a-4211-bf70-bdd272237208

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem embedding_strong' {P P' : Type} (L : Set (Set P)) (L' : Set (Set P'))
    (hne : ∀ l ∈ L, l.Nonempty) (hj : HasJoins L) (hL' : IsPartialPlane L')
    (f : P → P') (g : L → L') (he : IsEmbedding L L' f g) :
    IsStrongEmbedding L L' f g := by
  refine ⟨he, ?_⟩
  obtain ⟨hf, hg, hinc⟩ := he
  intro p l hpl
  obtain ⟨q, hq⟩ := hne l.1 l.2
  by_cases hpq : p = q
  · rw [hpq]; exact hq
  obtain ⟨m, hm, hpm, hqm⟩ := hj p q hpq
  have h1 : f p ∈ (g ⟨m, hm⟩ : Set P') := hinc p ⟨m, hm⟩ hpm
  have h2 : f q ∈ (g ⟨m, hm⟩ : Set P') := hinc q ⟨m, hm⟩ hqm
  have h3 : f q ∈ (g l : Set P') := hinc q l hq
  by_contra hcon
  have hne' : (g ⟨m, hm⟩ : Set P') ≠ (g l : Set P') := by
    intro heq
    have : (⟨m, hm⟩ : L) = l := hg (Subtype.ext heq)
    apply hcon
    rw [← this]; exact hpm
  have := hL' _ (g ⟨m, hm⟩).2 _ (g l).2 hne' ⟨h1, hpl⟩ ⟨h2, h3⟩
  exact hpq (hf this)

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {P P' : Type} (L : Set (Set P)) (L' : Set (Set P'))
    (hne : ∀ l ∈ L, l.Nonempty) (hj : HasJoins L) (hL' : IsPartialPlane L')
    (f : P → P') (g : L → L') (he : IsEmbedding L L' f g) :
    IsStrongEmbedding L L' f g :=
  embedding_strong' L L' hne hj hL' f g he
