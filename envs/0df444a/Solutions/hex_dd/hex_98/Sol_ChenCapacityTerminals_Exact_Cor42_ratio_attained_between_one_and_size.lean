-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.ratio_attained_between_one_and_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:21:16.74513+00:00
-- url     : https://prove2.me/submissions/1fc854fb-c8b2-4c89-ac3e-975a4c169372

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma rb_indeg_sum (l : List Arc) (X : Finset ℕ) :
    (∑ v ∈ X, (l.filter fun e => e.head = v).length) ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ v, ((a :: l).filter fun e => e.head = v).length =
        (if a.head = v then 1 else 0) + (l.filter fun e => e.head = v).length := by
      intro v
      by_cases h : a.head = v
      · simp [List.filter_cons, h]; omega
      · simp [List.filter_cons, h]
    simp only [h1, sum_add_distrib, List.length_cons]
    have h2 : (∑ v ∈ X, if a.head = v then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]; split_ifs <;> simp
    omega

theorem solution (G : Network) (r : ℕ) (S : Finset ℕ) (hS : OptimalRoot G r S)
    (hpos : 0 < cut G S) :
    -- masses b(v) = 1 + deg⁻(v); λ = f(S) is the rooted optimum
    let b : ℕ → ℕ := fun v => 1 + indegree G v
    -- the maximum R of λ b(X) / f(X) over rooted sides is attained ...
    (∃ X, RootSide G r X ∧ ∀ Y, RootSide G r Y →
      cut G S * (mass b Y : ℝ) / cut G Y ≤ cut G S * (mass b X : ℝ) / cut G X) ∧
    -- ... every ratio is at most M = n + m (so R ≤ M) ...
    (∀ X, RootSide G r X → cut G S * (mass b X : ℝ) / cut G X ≤ G.size) ∧
    -- ... and the ratio at the optimum S is at least 1 (so R ≥ 1)
    1 ≤ cut G S * (mass b S : ℝ) / cut G S := by
  intro b
  classical
  obtain ⟨hSr, hSopt⟩ := hS
  have hfpos : ∀ X, RootSide G r X → 0 < cut G X := fun X hX => lt_of_lt_of_le hpos (hSopt X hX)
  refine ⟨?_, ?_, ?_⟩
  · let F := G.vertices.powerset.filter fun X => RootSide G r X
    have hF : F.Nonempty := ⟨S, mem_filter.2 ⟨mem_powerset.2 hSr.1, hSr⟩⟩
    obtain ⟨X, hXF, hX⟩ := F.exists_max_image (fun X => cut G S * (mass b X : ℝ) / cut G X) hF
    refine ⟨X, (mem_filter.1 hXF).2, fun Y hY => hX Y (mem_filter.2 ⟨mem_powerset.2 hY.1, hY⟩)⟩
  · intro X hX
    have hf := hfpos X hX
    rw [div_le_iff₀ hf]
    have hmass : (mass b X : ℝ) ≤ G.size := by
      have : mass b X ≤ G.size := by
        unfold mass Network.size
        simp only [b, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        have h1 := card_le_card hX.1
        have h2 := rb_indeg_sum G.arcs X
        unfold indegree
        omega
      exact_mod_cast this
    have hmass0 : (0 : ℝ) ≤ mass b X := Nat.cast_nonneg _
    nlinarith [hSopt X hX]
  · rw [mul_comm, mul_div_assoc, div_self hpos.ne', mul_one]
    have : 1 ≤ mass b S := by
      obtain ⟨v, hv⟩ := hSr.2.1
      unfold mass
      calc 1 ≤ b v := by simp [b]
        _ ≤ ∑ w ∈ S, b w := single_le_sum (fun _ _ => Nat.zero_le _) hv
    exact_mod_cast this
