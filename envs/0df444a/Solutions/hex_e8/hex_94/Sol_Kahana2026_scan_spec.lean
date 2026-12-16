-- Prove2me | solution 1 for Kahana2026.scan_spec
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:23:27.648789+00:00
-- url     : https://prove2.me/submissions/8d09965b-eaa4-4cf9-a235-029207a9eb75

import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
import Mathlib
namespace Kahana2026

open Finset

theorem _root_.solution {X : Type} (elig : X → Prop) [DecidablePred elig] (score : X → ℝ)
    (xs : List X) :
    (scan elig score xs = none ↔ ∀ x ∈ xs, ¬ elig x) ∧
    ∀ c, scan elig score xs = some c →
      c ∈ xs ∧ elig c ∧ (∀ b ∈ xs, elig b → score b ≤ score c) ∧
      ∃ l r, xs = l ++ c :: r ∧ ∀ b ∈ l, elig b → score b < score c := by
  have hstep : ∀ (ys : List X) (x : X),
      scan elig score (ys ++ [x]) = step elig score (scan elig score ys) x := by
    intro ys x; simp [scan, List.foldl_append]
  induction xs using List.reverseRecOn with
  | nil => simp [scan]
  | append_singleton ys x ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [hstep]
    by_cases hx : elig x
    · cases hr : scan elig score ys with
      | none =>
        have hall := ih1.1 hr
        simp only [step, hx, ↓reduceIte]
        refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hx (h x (by simp))⟩, ?_⟩
        intro c hc
        simp only [Option.some.injEq] at hc
        subst hc
        refine ⟨by simp, hx, ?_, ys, [], by simp, fun b hb hbe => absurd hbe (hall b hb)⟩
        intro b hb hbe
        rcases List.mem_append.1 hb with hb | hb
        · exact absurd hbe (hall b hb)
        · simp at hb; subst hb; exact le_rfl
      | some y =>
        obtain ⟨hy1, hy2, hy3, l, r, hyl, hyr⟩ := ih2 y hr
        by_cases hlt : score y < score x
        · simp only [step, hx, hlt, ↓reduceIte]
          refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hx (h x (by simp))⟩, ?_⟩
          intro c hc
          simp only [Option.some.injEq] at hc
          subst hc
          refine ⟨by simp, hx, ?_, ys, [], by simp,
            fun b hb hbe => lt_of_le_of_lt (hy3 b hb hbe) hlt⟩
          intro b hb hbe
          rcases List.mem_append.1 hb with hb | hb
          · exact (hy3 b hb hbe).trans hlt.le
          · simp at hb; subst hb; exact le_rfl
        · simp only [step, hx, hlt, ↓reduceIte]
          refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hx (h x (by simp))⟩, ?_⟩
          intro c hc
          simp only [Option.some.injEq] at hc
          subst hc
          refine ⟨List.mem_append_left _ hy1, hy2, ?_, l, r ++ [x], by simp [hyl], hyr⟩
          intro b hb hbe
          rcases List.mem_append.1 hb with hb | hb
          · exact hy3 b hb hbe
          · simp at hb; subst hb; exact not_lt.1 hlt
    · simp only [step, hx, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [ih1]
        constructor
        · intro h b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact h b hb
          · simp at hb; subst hb; exact hx
        · intro h b hb; exact h b (List.mem_append_left _ hb)
      · intro c hc
        obtain ⟨hy1, hy2, hy3, l, r, hyl, hyr⟩ := ih2 c hc
        refine ⟨List.mem_append_left _ hy1, hy2, ?_, l, r ++ [x], by simp [hyl], hyr⟩
        intro b hb hbe
        rcases List.mem_append.1 hb with hb | hb
        · exact hy3 b hb hbe
        · simp at hb; subst hb; exact absurd hbe hx

end Kahana2026

