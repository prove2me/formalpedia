-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.loopless_gadget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:30:47.818062+00:00
-- url     : https://prove2.me/submissions/1dd7f6b1-a289-4fbd-9f6b-fc56700aa70d

import Mathlib
import Definitions.hex_3c.hex_6b.Def_AnonymousDirectedCounting_Exact_NetworkModel
set_option autoImplicit false
open AnonymousDirectedCounting.Exact
theorem solution {n : ℕ} (U W : Finset (Fin n)) (hdisj : Disjoint U W)
    (hcover : U ∪ W = Finset.univ) (ell c : ℕ) (hU : U.card = ell)
    (z z' : Fin n) (hz : z ∈ U) (hz' : z' ∈ W) (hc : c = 1 ∨ c = ell) :
    (∀ a : Fin n, gadgetArcs U W z z' c ell a a = 0) ∧
    StronglyConnected (gadgetArcs U W z z' c ell) ∧
    (∀ a ∈ U, a ≠ z →
      gadgetArcs U W z z' c ell z' a = 1 ∧
      (∀ y : Fin n, y ≠ z' → gadgetArcs U W z z' c ell y a = 0) ∧
      ∑ y : Fin n, gadgetArcs U W z z' c ell a y = ell / c) ∧
    (∀ a ∈ W,
      gadgetArcs U W z z' c ell z a = c ∧
      (∀ y : Fin n, y ≠ z → gadgetArcs U W z z' c ell y a = 0) ∧
      ∑ y : Fin n, gadgetArcs U W z z' c ell a y = ell) := by
  classical
  have hUW : ∀ a, a ∈ U → a ∉ W := fun a ha hw => Finset.disjoint_left.mp hdisj ha hw
  have hzz' : z ≠ z' := by
    rintro rfl; exact hUW _ hz hz'
  have hell : 0 < ell := by rw [← hU]; exact Finset.card_pos.mpr ⟨z, hz⟩
  have hcpos : 0 < c := by rcases hc with rfl | rfl <;> omega
  have hdivpos : 0 < ell / c := by
    rcases hc with rfl | rfl
    · simpa using hell
    · rw [Nat.div_self hell]; exact Nat.one_pos
  have hmem : ∀ a, a ∈ U ∨ a ∈ W := by
    intro a
    have : a ∈ U ∪ W := by rw [hcover]; exact Finset.mem_univ a
    exact Finset.mem_union.mp this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    unfold gadgetArcs
    have h1 : ¬ (a = z ∧ a ∈ W) := by
      rintro ⟨rfl, h⟩; exact hUW _ hz h
    have h2 : ¬ (a = z' ∧ a ∈ U) := by
      rintro ⟨rfl, h⟩; exact hUW _ h hz'
    have h3 : ¬ (a ∈ U ∧ a ≠ z ∧ a = z) := by
      rintro ⟨_, h, h'⟩; exact h h'
    have h4 : ¬ (a ∈ W ∧ a ≠ z' ∧ a = z) := by
      rintro ⟨_, _, rfl⟩; exact hUW _ hz (by assumption)
    simp only [h1, h2, h3, h4, if_false]
  · intro X hX hXu
    suffices h : ∃ x ∈ X, ∃ y ∈ Finset.univ \ X, 0 < gadgetArcs U W z z' c ell x y by
      obtain ⟨x, hx, y, hy, hpos⟩ := h
      calc 0 < gadgetArcs U W z z' c ell x y := hpos
        _ ≤ ∑ y ∈ Finset.univ \ X, gadgetArcs U W z z' c ell x y :=
          Finset.single_le_sum (f := fun y => gadgetArcs U W z z' c ell x y)
            (fun _ _ => Nat.zero_le _) hy
        _ ≤ ∑ x ∈ X, ∑ y ∈ Finset.univ \ X, gadgetArcs U W z z' c ell x y :=
          Finset.single_le_sum (f := fun x => ∑ y ∈ Finset.univ \ X, gadgetArcs U W z z' c ell x y)
            (fun _ _ => Nat.zero_le _) hx
    obtain ⟨y0, hy0⟩ : ∃ y, y ∉ X := by
      by_contra h
      push Not at h
      exact hXu (Finset.eq_univ_of_forall h)
    by_cases hzX : z ∈ X
    · rcases hmem y0 with hyU | hyW
      · by_cases hz'X : z' ∈ X
        · refine ⟨z', hz'X, y0, by simpa using hy0, ?_⟩
          unfold gadgetArcs
          simp only [hyU, and_self, if_true]
          omega
        · refine ⟨z, hzX, z', by simpa using hz'X, ?_⟩
          unfold gadgetArcs
          simp only [hz', and_self, if_true]
          omega
      · refine ⟨z, hzX, y0, by simpa using hy0, ?_⟩
        unfold gadgetArcs
        simp only [hyW, and_self, if_true]
        omega
    · obtain ⟨x, hx⟩ := hX
      have hxz : x ≠ z := by rintro rfl; exact hzX hx
      refine ⟨x, hx, z, by simpa using hzX, ?_⟩
      rcases hmem x with hxU | hxW
      · unfold gadgetArcs
        simp only [hxU, hxz, ne_eq, not_false_eq_true, and_self, if_true]
        omega
      · by_cases hxz' : x = z'
        · subst hxz'
          unfold gadgetArcs
          simp only [hz, and_self, if_true]
          omega
        · unfold gadgetArcs
          simp only [hxW, hxz', ne_eq, not_false_eq_true, and_self, if_true]
          omega
  · intro a haU haz
    have haW : a ∉ W := hUW a haU
    have haz' : a ≠ z' := by rintro rfl; exact haW hz'
    refine ⟨?_, ?_, ?_⟩
    · unfold gadgetArcs
      simp [haW, haU, haz, Ne.symm hzz']
    · intro y hy
      unfold gadgetArcs
      simp [haW, hy, haz]
    · unfold gadgetArcs
      simp [haz, haz', haW, haU, Finset.sum_add_distrib, Finset.sum_ite_eq']
  · intro a haW
    have haU : a ∉ U := fun h => hUW a h haW
    have haz : a ≠ z := by rintro rfl; exact haU hz
    refine ⟨?_, ?_, ?_⟩
    · unfold gadgetArcs
      simp [haW, hzz', haz, hUW z hz]
    · intro y hy
      unfold gadgetArcs
      simp [hy, haU, haz]
    · unfold gadgetArcs
      by_cases haz' : a = z'
      · subst haz'
        simp [haz, haU, Finset.sum_add_distrib, Finset.sum_ite_eq', hU, Finset.sum_boole]
      · simp [haz, haz', haU, haW, Finset.sum_add_distrib, Finset.sum_ite_eq']
