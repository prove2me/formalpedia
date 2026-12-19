-- Prove2me | solution 1 for ChoresWMMS.single_item_not_prop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:07:46.402678+00:00
-- url     : https://prove2.me/submissions/0b0f88b7-2788-4c6e-afc2-46bf1c1ba77f

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Nontrivial N]
    (I : ChoresWMMS.Instance N Unit) (hV : I.Valid) (hN : I.Normalized)
    (hpos : ∀ i, 0 < I.v i ()) :
    (∀ A : Unit → N, ¬ I.cost (A ()) (bundle A (A ())) ≤ I.w (A ()) * I.cost (A ()) univ) ∧
    (∀ k : N, (∀ j, I.w j ≤ I.w k) → IsApproxWMMS I 1 (fun _ => k)) := by
  have hcostu : ∀ i, I.cost i univ = I.v i () := by intro i; simp [Instance.cost]
  have hbund : ∀ (A : Unit → N) (i j : N), I.cost i (bundle A j) = if A () = j then I.v i () else 0 := by
    intro A i j
    unfold Instance.cost bundle
    by_cases h : A () = j
    · rw [if_pos h]
      have : univ.filter (fun e : Unit => A e = j) = univ := by
        ext x; cases x; simp [h]
      rw [this]; simp
    · rw [if_neg h]
      have : univ.filter (fun e : Unit => A e = j) = ∅ := by
        ext x; cases x; simp [h]
      rw [this]; simp
  constructor
  · intro A hprop
    set i := A () with hi
    rw [hbund, if_pos rfl, hcostu] at hprop
    -- w_i < 1 since another agent has positive weight
    obtain ⟨j, hj⟩ := exists_ne i
    have hw1 : I.w i < 1 := by
      have hsum : I.w i + I.w j ≤ ∑ l, I.w l := by
        rw [← Finset.sum_pair hj.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => (hV.1 l).le
      have := hV.1 j
      rw [hN] at hsum
      linarith
    have := hpos i
    nlinarith
  · intro k hk i
    rw [hbund]
    have hW0 : 0 ≤ WMMS I i := by
      unfold WMMS
      apply mul_nonneg (hV.1 i).le
      apply Finset.le_inf'
      intro A _
      unfold unfairness
      obtain ⟨j⟩ := ‹Nonempty N›
      exact le_trans (div_nonneg (Finset.sum_nonneg fun e _ => hV.2 i e) (hV.1 j).le)
        (Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (mem_univ j))
    split_ifs with h
    · have h' : k = i := h
      subst h'
      rw [one_mul]
      unfold WMMS
      have hwk := hV.1 k
      have : I.v k () / I.w k ≤ univ.inf' univ_nonempty fun A => unfairness I k A := by
        apply Finset.le_inf'
        intro A _
        unfold unfairness
        calc I.v k () / I.w k ≤ I.v k () / I.w (A ()) :=
              div_le_div_of_nonneg_left (hV.2 k ()) (hV.1 _) (hk _)
          _ = I.cost k (bundle A (A ())) / I.w (A ()) := by rw [hbund, if_pos rfl]
          _ ≤ _ := Finset.le_sup' (fun j => I.cost k (bundle A j) / I.w j) (mem_univ (A ()))
      rw [div_le_iff₀ hwk] at this
      linarith
    · linarith
