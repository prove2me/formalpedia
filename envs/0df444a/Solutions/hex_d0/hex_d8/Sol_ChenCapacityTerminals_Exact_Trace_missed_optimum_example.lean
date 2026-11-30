-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.missed_optimum_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:05:03.020121+00:00
-- url     : https://prove2.me/submissions/c7d280eb-d9f4-4297-a034-71e8b84260b3

import Definitions.hex_16.hex_3f.Def_CCT_TraceExample
import Mathlib.Tactic

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Trace

theorem trace_single_arc {P : ℕ} (X : Finset (TV P)) (u v : TV P) (hu : u ∉ X) (hv : v ∈ X) :
    cap u v ≤ enter X := by
  unfold enter
  calc cap u v ≤ ∑ w ∈ Xᶜ, cap w v :=
        Finset.single_le_sum (f := fun w => cap w v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_compl.mpr hu)
    _ ≤ ∑ v' ∈ X, ∑ w ∈ Xᶜ, cap w v' :=
        Finset.single_le_sum (f := fun v' => ∑ w ∈ Xᶜ, cap w v') (fun _ _ => Nat.zero_le _) hv

theorem trace_sum_univ_to {P : ℕ} (v : TV P) :
    ∑ u : TV P, cap u v = ∑ b : Bool, cap (.inl b) v + ∑ p : Fin P × Bool, cap (.inr p) v :=
  Fintype.sum_sum_type _

theorem trace_pairs_value {P : ℕ} (S : Finset (Fin P)) :
    enter (S.biUnion fun i => ({.inr (i, true), .inr (i, false)} : Finset (TV P))) =
      17 * S.card := by
  set X := S.biUnion fun i => ({.inr (i, true), .inr (i, false)} : Finset (TV P)) with hX
  have memX : ∀ (j : Fin P) (y : Bool), (.inr (j, y) : TV P) ∈ X ↔ j ∈ S := by
    intro j y
    simp only [hX, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, h | h⟩ <;> (simp only [Sum.inr.injEq, Prod.mk.injEq] at h; rw [h.1]; exact hi)
    · intro hj; refine ⟨j, hj, ?_⟩; cases y <;> simp
  have rX : (.inl false : TV P) ∉ X := by
    simp [hX, Finset.mem_biUnion]
  have inner_a : ∀ i ∈ S, ∑ u ∈ Xᶜ, cap u (.inr (i, true)) = 17 := by
    intro i hi
    rw [Finset.sum_eq_single (.inl false)]
    · rfl
    · intro u hu hne
      rcases u with (_ | _) | ⟨j, y⟩
      · exact absurd rfl hne
      · simp
      · simp only [cap_pair]
        rw [if_neg]
        rintro ⟨rfl, hy⟩
        have : y = false := by simpa using hy
        subst this
        exact (Finset.mem_compl.mp hu) ((memX j false).mpr hi)
    · intro h; exact absurd (Finset.mem_compl.mpr rX) h
  have inner_b : ∀ i ∈ S, ∑ u ∈ Xᶜ, cap u (.inr (i, false)) = 0 := by
    intro i hi
    apply Finset.sum_eq_zero
    intro u hu
    rcases u with (_ | _) | ⟨j, y⟩
    · simp
    · simp
    · simp only [cap_pair]
      rw [if_neg]
      rintro ⟨rfl, hy⟩
      have : y = true := by simpa using hy
      subst this
      exact (Finset.mem_compl.mp hu) ((memX j true).mpr hi)
  unfold enter
  rw [hX, Finset.sum_biUnion]
  · rw [← hX]
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_pair (by simp), inner_a i hi, inner_b i hi]
    norm_num
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with h | h <;>
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h <;> exact hij h.1

theorem solution (P : ℕ) :
    -- every whole pair is a sink side of value 17
    (∀ i : Fin P, enter ({.inr (i, true), .inr (i, false)} : Finset (TV P)) = 17) ∧
    -- a nonempty union of j whole pairs excluding h costs 17 j
    (∀ S : Finset (Fin P),
      enter (S.biUnion fun i => ({.inr (i, true), .inr (i, false)} : Finset (TV P))) =
        17 * S.card) ∧
    -- the singleton {a_i} supplies the initial upper bound 118
    (∀ i : Fin P, enter ({.inr (i, true)} : Finset (TV P)) = 118) ∧
    -- the singleton {h} costs 87 + 2P (343 for P = 128)
    enter ({.inl true} : Finset (TV P)) = 87 + 2 * P ∧
    -- a side containing h pays at least 87
    (∀ X : Finset (TV P), .inl false ∉ X → .inl true ∈ X → 87 ≤ enter X) ∧
    -- a side splitting a pair pays at least 101
    (∀ (X : Finset (TV P)) (i : Fin P) (x : Bool),
      .inr (i, x) ∈ X → .inr (i, !x) ∉ X → 101 ≤ enter X) ∧
    -- hence the optimum value over nonempty rooted sides is 17
    (∀ X : Finset (TV P), .inl false ∉ X → X.Nonempty → 17 ≤ enter X) := by
  refine ⟨fun i => ?_, trace_pairs_value, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have := trace_pairs_value (P := P) {i}
    simpa using this
  · unfold enter
    rw [Finset.sum_singleton]
    have h := Finset.sum_compl_add_sum ({.inr (i, true)} : Finset (TV P))
      (fun u => cap u (.inr (i, true)))
    rw [Finset.sum_singleton, trace_sum_univ_to] at h
    simp only [Fintype.sum_bool, Fintype.sum_prod_type, cap_pair, cap_h_out, cap_r_a] at h
    simp at h
    omega
  · unfold enter
    rw [Finset.sum_singleton]
    have h := Finset.sum_compl_add_sum ({.inl true} : Finset (TV P)) (fun u => cap u (.inl true))
    rw [Finset.sum_singleton, trace_sum_univ_to] at h
    simp only [Fintype.sum_bool, cap_pair_h, cap_h_out, cap_r_h] at h
    simp at h
    omega
  · intro X hr hh
    exact le_trans (by simp) (trace_single_arc X (.inl false) (.inl true) hr hh)
  · intro X i x hx hnx
    have := trace_single_arc X (.inr (i, !x)) (.inr (i, x)) hnx hx
    simpa using this
  · intro X hr ⟨v, hv⟩
    rcases v with (_ | _) | ⟨i, x⟩
    · exact absurd hv hr
    · exact le_trans (by simp) (trace_single_arc X (.inl false) (.inl true) hr hv)
    · by_cases hp : (.inr (i, !x) : TV P) ∈ X
      · have ha : (.inr (i, true) : TV P) ∈ X := by cases x <;> simp_all
        exact le_trans (by simp) (trace_single_arc X (.inl false) (.inr (i, true)) hr ha)
      · have := trace_single_arc X (.inr (i, !x)) (.inr (i, x)) hp hv
        simp at this
        omega
