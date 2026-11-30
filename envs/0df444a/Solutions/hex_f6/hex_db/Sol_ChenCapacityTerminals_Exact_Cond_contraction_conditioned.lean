-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.contraction_conditioned
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:19:30.889292+00:00
-- url     : https://prove2.me/submissions/cec341a9-71d1-4964-a93c-e85ab1c6ca67

import Theorems.hex_d1.hex_5a.Thm_ChenCapacityTerminals_Exact_Batch_restriction_cut_and_size

set_option autoImplicit false

open ChenCapacityTerminals.Exact.Batch

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (N P A : Finset V) (hqN : q ∉ N) (hPA : P ⊆ A) (b : V → ℕ)
    (hb : ∀ v ∈ N, 1 + (arcs.filter fun e => hd e = v).card ≤ b v)
    (L Cd t : ℝ) (hL : 0 < L) (hCt : 0 < Cd * t)
    -- inequality (2) of Theorem 2.1 for every nonroot set avoiding the terminals P
    (h2 : ∀ X ⊆ N, Disjoint X P →
      (X.sum fun v => (b v : ℝ)) ≤ Cd * t *
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) / L) :
    -- contracting A ⊇ P (and the root) to q: every remaining sink side keeps its capacity ...
    (∀ X ⊆ N \ A,
      ((arcs.filter fun e => hd e ∈ N \ A).sum fun e =>
          if (if tl e ∈ N \ A then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- ... and the contracted graph is conditioned at rate η = L / (Cd t)
    (∀ X ⊆ N \ A, L / (Cd * t) * (X.sum fun v => (b v : ℝ)) ≤
      (arcs.filter fun e => hd e ∈ N \ A).sum fun e =>
        if (if tl e ∈ N \ A then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) := by
  have hq : q ∉ N \ A := fun h => hqN (mem_sdiff.mp h).1
  obtain ⟨hcut, -⟩ := restriction_cut_and_size arcs tl hd c q (N \ A) hq b
    (fun v hv => hb v (mem_sdiff.mp hv).1)
  refine ⟨hcut, fun X hX => ?_⟩
  rw [hcut X hX]
  have hXN : X ⊆ N := hX.trans sdiff_subset
  have hXP : Disjoint X P := by
    rw [disjoint_left]; intro v hv hvP
    exact (mem_sdiff.mp (hX hv)).2 (hPA hvP)
  have h := h2 X hXN hXP
  rw [le_div_iff₀ hL] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hCt]
  linarith
