-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.child_region_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:22.091208+00:00
-- url     : https://prove2.me/submissions/560adb07-977e-43fb-9c67-4b7a5aff4c8a

import Theorems.hex_1a.hex_90.Thm_ChenCapacityTerminals_Exact_Batch_one_group_minimizer
import Theorems.hex_d1.hex_5a.Thm_ChenCapacityTerminals_Exact_Batch_restriction_cut_and_size

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Batch

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (N : Finset V) (q : V) (hqN : q ∉ N) (U η : ℝ) (hU : 0 < U)
    (hη : 0 < η) (b : V → ℕ) (hb : ∀ v ∈ N, 1 + (arcs.filter fun e => hd e = v).card ≤ b v)
    -- D is conditioned at rate η for the mass b
    (hcond : ∀ X ⊆ N, η * (X.sum fun v => (b v : ℝ)) ≤
      arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0)
    -- B is the Lemma 3.1 minimizer for the group J
    (J B : Finset V) (hBN : B ⊆ N)
    (hB : ∀ X : Finset V, X ⊆ N →
      (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) - U * (J ∩ B).card ≤
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J ∩ X).card) :
    -- the child region D|B has size (vertices incl. q, plus arcs) at most 1 + (U/η) |J ∩ B|
    ((B.card + 1 + (arcs.filter fun e => hd e ∈ B).card : ℕ) : ℝ) ≤
      1 + U / η * (J ∩ B).card := by
  have h31 := (one_group_minimizer arcs tl hd c hc N U hU J B hBN hB).2.2.2
    (fun v => (b v : ℝ)) η hη (fun X hX => hcond X hX)
  have hqB : q ∉ B := fun h => hqN (hBN h)
  have hsize := (restriction_cut_and_size arcs tl hd c q B hqB b
    (fun v hv => hb v (hBN hv))).2
  have hsizeR : ((B.card + 1 + (arcs.filter fun e => hd e ∈ B).card : ℕ) : ℝ) ≤
      ((1 + ∑ v ∈ B, b v : ℕ) : ℝ) := by exact_mod_cast hsize
  push_cast at hsizeR h31 ⊢
  linarith
