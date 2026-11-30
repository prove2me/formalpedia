-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.control_agg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:35.597363+00:00
-- url     : https://prove2.me/submissions/f9be30fe-e3cc-40e7-a054-f5d42c0abc51

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

open Finset NetworkEquilibriumCLS.LinearNash

theorem node_bias (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (L : List (Fin G.n)) (hL : L.Nodup)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ L then G.wt q * G.wt r else 0) (hq : 0 < G.wt q)
    (c : Bool)
    (hdom : ((L.filter (fun r => b r = c)).map G.wt).sum <
      ((L.filter (fun r => b r = !c)).map G.wt).sum) : b q = c := by
  apply NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated G.edgeW b hb q L.toFinset c
  have hc : ∑ r ∈ L.toFinsetᶜ, symW G.edgeW q r = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [hN r, if_neg (by simpa using hr)]
  have key : ∀ d : Bool, ∑ r ∈ L.toFinset.filter (fun r => b r = d), symW G.edgeW q r =
      G.wt q * ((L.filter (fun r => b r = d)).map G.wt).sum := by
    intro d
    have e : L.toFinset.filter (fun r => b r = d) = (L.filter (fun r => b r = d)).toFinset := by
      ext r; simp
    rw [e, List.sum_toFinset _ (hL.filter _), ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [hN r, if_pos (List.mem_of_mem_filter hr)]
  rw [hc, add_zero, key, key]
  exact Nat.mul_lt_mul_of_pos_left hdom hq

theorem ND_sum_split {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem ND_sum_const {α : Type} (l : List α) (f : α → ℕ) (ρ : ℕ) (h : ∀ r ∈ l, f r = ρ) :
    (l.map f).sum = l.length * ρ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h a (by simp), ih (fun r hr => h r (by simp [hr]))]; ring

theorem solution (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (C c1 : Fin G.n) (Rs Os : List (Fin G.n)) (ρ : ℕ)
    (hL : (c1 :: (Rs ++ Os)).Nodup)
    (hN : ∀ r, symW G.edgeW C r = if r ∈ c1 :: (Rs ++ Os) then G.wt C * G.wt r else 0)
    (hC : 0 < G.wt C) (hc1 : b c1 = true) (hRw : ∀ r ∈ Rs, G.wt r = ρ)
    (hc1w : G.wt c1 + ρ = Rs.length * ρ) (hO : (Os.map G.wt).sum < ρ) :
    b C = Rs.all (fun r => !b r) := by
  have split := fun (l : List (Fin G.n)) (d : Bool) =>
    ND_sum_split l (fun r => decide (b r = d)) G.wt
  have hR := ND_sum_const Rs G.wt ρ hRw
  cases hall : Rs.all (fun r => !b r)
  · -- some R is true: C = false
    obtain ⟨r0, hr0, hr0t⟩ : ∃ r0 ∈ Rs, b r0 = true := by
      simpa using hall
    apply node_bias G b hb C _ hL hN hC false
    simp only [List.filter_cons, List.filter_append, List.map_append, List.sum_append, hc1]
    simp only [Bool.not_false, decide_true, if_true, decide_false, Bool.false_eq_true, if_false,
      List.map_cons, List.sum_cons]
    have s1 := split Rs false
    have s2 := split Os false
    -- the true part of Rs contains r0
    have hpos : ρ ≤ ((Rs.filter (fun r => !decide (b r = false))).map G.wt).sum := by
      have hm : r0 ∈ Rs.filter (fun r => !decide (b r = false)) := by simp [hr0, hr0t]
      have := List.single_le_sum (l := (Rs.filter (fun r => !decide (b r = false))).map G.wt)
        (fun _ _ => Nat.zero_le _) (G.wt r0) (List.mem_map_of_mem hm)
      rw [hRw r0 hr0] at this; exact this
    have e1 : (fun r => !decide (b r = false)) = (fun r => decide (b r = true)) := by
      funext r; cases b r <;> rfl
    rw [e1] at hpos s1
    have e2 : (fun r => !decide (b r = false)) = (fun r => decide (b r = true)) := e1
    rw [e2] at s2
    simp only [Bool.true_eq_false, decide_false, Bool.false_eq_true, if_false, List.map_append,
      List.sum_append] at s1 s2 ⊢
    rw [hR] at s1
    generalize Rs.length * ρ = K at s1 hc1w
    omega
  · -- all R false: C = true
    have hRf : ∀ r ∈ Rs, b r = false := by simpa using hall
    have ht : Rs.filter (fun r => decide (b r = true)) = [] := by
      apply List.filter_eq_nil_iff.2; intro r hr; simp [hRf r hr]
    have hf : Rs.filter (fun r => decide (b r = false)) = Rs := by
      apply List.filter_eq_self.2; intro r hr; simp [hRf r hr]
    have s2 := split Os true
    have e1 : (fun r => !decide (b r = true)) = (fun r => decide (b r = false)) := by
      funext r; cases b r <;> rfl
    rw [e1] at s2
    apply node_bias G b hb C _ hL hN hC true
    simp only [Bool.not_true]
    rw [List.filter_cons, List.filter_cons, List.filter_append, List.filter_append, ht, hf]
    simp only [hc1, decide_true, if_true, Bool.false_eq_true, Bool.true_eq_false, decide_false, if_false,
      List.nil_append, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    rw [hR]
    omega
