-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cond.conditioning_flow_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:26:32.019836+00:00
-- url     : https://prove2.me/submissions/e1e89a76-961d-48be-a1fd-1ed41ec904ff

import Theorems.hex_26.hex_30.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_iff

set_option autoImplicit false

open Finset FlowsNetworks.MaxFlow

theorem solution {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (q : N)
    (b : N → ℝ) (hb : ∀ v, 0 ≤ b v) (η : ℝ) (hη : 0 ≤ η) :
    -- the network is conditioned at rate η: (3) holds for every set of nonroots ...
    (∀ X : Finset N, q ∉ X → η * X.sum b ≤ arcSum G G.cap Xᶜ X) ↔
    -- ... iff one flow from the root delivers η b(v) to every nonroot v
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      ∀ v, v ≠ q → -netFlowOut G g v = η * b v := by
  have h := ChenCapacityTerminals.Exact.Cert.demand_feasibility_iff G {q} (fun v => η * b v)
    (fun v => mul_nonneg hη (hb v))
  have hsum : ∀ X : Finset N, (X.sum fun v => η * b v) = η * X.sum b := fun X => (mul_sum _ _ _).symm
  constructor
  · intro hc
    obtain ⟨g, hg1, hg2, hg3⟩ := h.mp (fun X hX => by
      rw [hsum]
      exact hc X (fun hq => disjoint_left.mp hX hq (mem_singleton_self q)))
    exact ⟨g, hg1, hg2, fun v hv => hg3 v (by simpa using hv)⟩
  · rintro ⟨g, hg1, hg2, hg3⟩ X hqX
    have := h.mpr ⟨g, hg1, hg2, fun v hv => hg3 v (by simpa using hv)⟩ X
      (disjoint_singleton_right.mpr hqX)
    rwa [hsum] at this
