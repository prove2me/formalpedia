-- Prove2me | solution 1 for IdentifyControl.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:06:08.316316+00:00
-- url     : https://prove2.me/submissions/277556b9-b772-4b52-8762-f103403aae02

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

open IdentifyControl

theorem solution {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty)
    (hX : IsBinary X) (S : Finset E) (hS : IsIdentifying X S) :
    IsControlling X Set.univ S := by
  classical
  intro c _ xstar hxstar
  -- X is finite
  have hfin : X.Finite := by
    apply Set.Finite.subset (Set.finite_range (fun f : E → Bool => fun e => if f e then (1:ℝ) else 0))
    intro x hx
    refine ⟨fun e => decide (x e = 1), ?_⟩
    funext e
    rcases hX x hx e with h | h <;> simp [h]
  obtain ⟨B, hB⟩ := (hfin.image (fun x => |c x|)).bddAbove
  have hBx : ∀ x ∈ X, |c x| ≤ B := fun x hx => hB ⟨x, hx, rfl⟩
  set M : ℝ := 2 * B + 1 with hM
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hBx xstar hxstar)
  refine ⟨fun e => if xstar e = 1 then -M else M, ?_⟩
  intro x hx
  -- each term is nonnegative
  have hterm : ∀ e, 0 ≤ (if xstar e = 1 then -M else M) * (x e - xstar e) := by
    intro e
    rcases hX x hx e with h1 | h1 <;> rcases hX xstar hxstar e with h2 | h2 <;>
      simp [h1, h2] <;> linarith
  have key : ∑ e ∈ S, (if xstar e = 1 then -M else M) * x e -
      ∑ e ∈ S, (if xstar e = 1 then -M else M) * xstar e =
      ∑ e ∈ S, (if xstar e = 1 then -M else M) * (x e - xstar e) := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext e; ring
  by_cases hxx : x = xstar
  · subst hxx; exact le_refl _
  · obtain ⟨e, heS, hne'⟩ := hS x hx xstar hxstar hxx
    have hbig : M ≤ (if xstar e = 1 then -M else M) * (x e - xstar e) := by
      rcases hX x hx e with h1 | h1 <;> rcases hX xstar hxstar e with h2 | h2 <;>
        simp_all
    have hsum : M ≤ ∑ e ∈ S, (if xstar e = 1 then -M else M) * (x e - xstar e) := by
      calc M ≤ (if xstar e = 1 then -M else M) * (x e - xstar e) := hbig
        _ ≤ _ := Finset.single_le_sum (fun i _ => hterm i) heS
    have h1 := hBx x hx
    have h2 := hBx xstar hxstar
    rw [abs_le] at h1 h2
    linarith
