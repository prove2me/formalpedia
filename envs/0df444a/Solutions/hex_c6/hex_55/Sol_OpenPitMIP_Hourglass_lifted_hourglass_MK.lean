-- Prove2me | solution 1 for OpenPitMIP.Hourglass.lifted_hourglass_MK
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:50:01.533567+00:00
-- url     : https://prove2.me/submissions/d68ea030-71d6-4c2c-bfad-80f48d5b269f

import Mathlib
import Definitions.hex_56.hex_64.Def_OpenPitMIP_Hourglass_Setting

open OpenPitMIP.Hourglass

namespace LiftedHourglassMKAux

/-- Membership in `cl(b)`: `b'` is `b`, or `b'` is reachable from `b` along arcs. -/
theorem mem_mkCl {B : Type} [Fintype B] (A : B → B → Prop) (b b' : B) :
    b' ∈ mkCl A b ↔ b' = b ∨ Relation.TransGen A b b' := by
  classical
  unfold mkCl mkPrec
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ b')

/-- Membership in `rcl(b)`: `b'` is `b`, or `b` is reachable from `b'` along arcs. -/
theorem mem_mkRcl {B : Type} [Fintype B] (A : B → B → Prop) (b b' : B) :
    b' ∈ mkRcl A b ↔ b' = b ∨ Relation.TransGen A b' b := by
  classical
  unfold mkRcl mkPrec
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ b')

/-- The precedence rule of MK propagates along directed paths: if `0 < x u` and there is a
directed path from `u` to `w`, then `x w = 1`. -/
theorem reach_one {B : Type} (A : B → B → Prop) (x : B → ℝ)
    (h : ∀ b b', A b b' → 0 < x b → x b' = 1) {u w : B}
    (huw : Relation.TransGen A u w) (hu : 0 < x u) : x w = 1 := by
  induction huw with
  | single hab => exact h _ _ hab hu
  | tail _ hbc ih => exact h _ _ hbc (by rw [ih]; exact one_pos)

end LiftedHourglassMKAux

theorem solution {B : Type} [Fintype B] [DecidableEq B]
    (A : B → B → Prop) (hA : ∀ b, ¬ Relation.TransGen A b b)
    (q : B → ℝ) (hq : ∀ b, 0 < q b) (U : ℝ) (hU : 0 < U)
    (b : B) (S : Finset B) (hS : S ⊆ mkCl A b \ {b}) (hqS : U ≤ ∑ b' ∈ S, q b') :
    ∀ v ∈ MK A q U,
      ((∑ b' ∈ S, q b') + q b - U) * v.1 b + ∑ b' ∈ mkRcl A b \ {b}, q b' * v.2.1 b'
        ≤ ∑ b' ∈ S ∪ {b}, q b' * v.2.2 b' := by
  rintro ⟨x, yP, yW⟩ ⟨hcap, hsum, hle, hprec, hnn⟩
  dsimp only at hcap hsum hle hprec hnn ⊢
  -- Elements of `S` are different from `b` and reachable from `b`.
  have hSmem : ∀ b' ∈ S, b' ≠ b ∧ Relation.TransGen A b b' := by
    intro b' hb'
    have h1 := Finset.mem_sdiff.mp (hS hb')
    have h2 : b' ≠ b := fun h => h1.2 (Finset.mem_singleton.mpr h)
    rcases (LiftedHourglassMKAux.mem_mkCl A b b').mp h1.1 with h3 | h3
    · exact absurd h3 h2
    · exact ⟨h2, h3⟩
  -- Elements of `rcl(b) \ {b}` are different from `b` and reach `b`.
  have hRmem : ∀ b' ∈ mkRcl A b \ {b}, b' ≠ b ∧ Relation.TransGen A b' b := by
    intro b' hb'
    have h1 := Finset.mem_sdiff.mp hb'
    have h2 : b' ≠ b := fun h => h1.2 (Finset.mem_singleton.mpr h)
    rcases (LiftedHourglassMKAux.mem_mkRcl A b b').mp h1.1 with h3 | h3
    · exact absurd h3 h2
    · exact ⟨h2, h3⟩
  -- `x = yP + yW` is nonnegative.
  have hxnn : ∀ c, 0 ≤ x c := fun c => by
    rw [← hsum c]
    exact add_nonneg (hnn c).1 (hnn c).2
  by_cases hxb : 0 < x b
  · -- Case `0 < x b`: every block of `S` has `x = 1`.
    have hS1 : ∀ b' ∈ S, yW b' = 1 - yP b' := by
      intro b' hb'
      have hx1 : x b' = 1 := LiftedHourglassMKAux.reach_one A x hprec (hSmem b' hb').2 hxb
      have hs := hsum b'
      linarith
    have hbS : b ∉ S := fun hb => (hSmem b hb).1 rfl
    have hdisjSb : Disjoint S {b} := Finset.disjoint_singleton_right.mpr hbS
    -- Acyclicity: no block is both in `S` and a successor of `b`.
    have hdisj : Disjoint (S ∪ {b}) (mkRcl A b \ {b}) := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      have hR := hRmem c hc'
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hA b ((hSmem c hc).2.trans hR.2)
      · exact hR.1 (Finset.mem_singleton.mp hc)
    -- The knapsack row restricted to the three disjoint pieces `S`, `{b}`, `rcl(b) \ {b}`.
    have hcap' : (∑ b' ∈ S, q b' * yP b') + q b * yP b
        + (∑ b' ∈ mkRcl A b \ {b}, q b' * yP b') ≤ U := by
      have h1 : ∑ b' ∈ (S ∪ {b}) ∪ (mkRcl A b \ {b}), q b' * yP b' ≤ ∑ b', q b' * yP b' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg (hq i).le (hnn i).1)
      rw [Finset.sum_union hdisj, Finset.sum_union hdisjSb, Finset.sum_singleton] at h1
      exact h1.trans hcap
    -- On `S` the waste part is the complement of the processed part.
    have hWS : (∑ b' ∈ S, q b' * yW b') = (∑ b' ∈ S, q b') - (∑ b' ∈ S, q b' * yP b') := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b' hb'
      rw [hS1 b' hb']
      ring
    have hRHS : (∑ b' ∈ S ∪ {b}, q b' * yW b') = (∑ b' ∈ S, q b' * yW b') + q b * yW b := by
      rw [Finset.sum_union hdisjSb, Finset.sum_singleton]
    have hmul : ((∑ b' ∈ S, q b') - U) * x b ≤ (∑ b' ∈ S, q b') - U :=
      mul_le_of_le_one_right (sub_nonneg.mpr hqS) (hle b)
    have hyWb : q b * yW b = q b * x b - q b * yP b := by
      rw [← hsum b]
      ring
    have hexp : ((∑ b' ∈ S, q b') + q b - U) * x b
        = ((∑ b' ∈ S, q b') - U) * x b + q b * x b := by
      ring
    rw [hRHS, hWS, hyWb, hexp]
    linarith
  · -- Case `x b = 0`: no successor of `b` carries any `yP`.
    have hxb0 : x b = 0 := le_antisymm (not_lt.mp hxb) (hxnn b)
    have hR0 : ∀ b' ∈ mkRcl A b \ {b}, q b' * yP b' = 0 := by
      intro b' hb'
      have hx' : x b' ≤ 0 := by
        apply not_lt.mp
        intro hpos
        have h1 : x b = 1 := LiftedHourglassMKAux.reach_one A x hprec (hRmem b' hb').2 hpos
        rw [hxb0] at h1
        exact zero_ne_one h1
      have h1 : yP b' ≤ 0 := by
        have hs := hsum b'
        have hw := (hnn b').2
        linarith
      have h2 : yP b' = 0 := le_antisymm h1 (hnn b').1
      rw [h2, mul_zero]
    rw [hxb0, mul_zero, Finset.sum_eq_zero hR0, add_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq i).le (hnn i).2)
