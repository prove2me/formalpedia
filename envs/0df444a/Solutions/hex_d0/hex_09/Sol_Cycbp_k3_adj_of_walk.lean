-- Prove2me | solution 1 for Cycbp.k3_adj_of_walk
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:08:27.556483+00:00
-- url     : https://prove2.me/submissions/3640e4ef-1660-49d8-8623-31554df5f612

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

open SimpleGraph

theorem solution {V : Type*} (G : SimpleGraph V) (i : ℕ) :
    ∀ {x y : V} (p : G.Walk x y), p.length ≤ 2 ^ i → x = y ∨ (Cycbp.proc 3 G i).Adj x y := by
  induction i with
  | zero =>
      intro x y p hp
      simp only [pow_zero] at hp
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h0 | h1
      · exact Or.inl (p.eq_of_length_eq_zero h0)
      · refine Or.inr ?_
        have hadj : G.Adj x y := p.adj_of_length_eq_one h1
        simpa [Cycbp.proc] using hadj
  | succ i ih =>
      intro x y p hp
      -- Splitting point at distance 2^i along the walk.
      set n : ℕ := 2 ^ i with hn
      have hp' : p.length ≤ 2 * n := by
        have h : (2 : ℕ) ^ (i + 1) = 2 * n := by rw [hn]; ring
        omega
      set m : V := p.getVert n with hm
      have htake_len : (p.take n).length ≤ n := by
        rw [Walk.take_length]
        exact Nat.min_le_left _ _
      have hdrop_len : (p.drop n).length ≤ n := by
        rw [Walk.drop_length]
        omega
      have hx := ih (p.take n) htake_len
      have hy := ih (p.drop n) hdrop_len
      rw [← hm] at hx hy
      -- The successor graph contains the previous graph.
      have hproc_succ : Cycbp.proc 3 G (i + 1) = Cycbp.step 3 (Cycbp.proc 3 G i) := by
        unfold Cycbp.proc
        exact Function.iterate_succ_apply' _ _ _
      have hlift : ∀ {a b : V}, (Cycbp.proc 3 G i).Adj a b →
          (Cycbp.proc 3 G (i + 1)).Adj a b := by
        intro a b hab
        rw [hproc_succ]
        exact Or.inl hab
      rcases hx with hxeq | hxadj
      · rcases hy with hyeq | hyadj
        · exact Or.inl (by rw [hxeq, hyeq])
        · refine Or.inr ?_
          rw [hxeq]
          exact hlift hyadj
      · rcases hy with hyeq | hyadj
        · refine Or.inr ?_
          rw [← hyeq]
          exact hlift hxadj
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · refine Or.inr ?_
            rw [hproc_succ]
            refine Or.inr ⟨hxy, ?_⟩
            -- The two edges in G_i form a simple path x-m-y of length two.
            have hxm : x ≠ m := (Cycbp.proc 3 G i).ne_of_adj hxadj
            have hmy : m ≠ y := (Cycbp.proc 3 G i).ne_of_adj hyadj
            refine ⟨Walk.cons hxadj (Walk.cons hyadj Walk.nil), ?_, by simp⟩
            simp [hxy, hxm, hmy]
