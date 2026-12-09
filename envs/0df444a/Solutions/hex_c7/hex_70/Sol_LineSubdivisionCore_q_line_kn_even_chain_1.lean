-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kn_even_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:47:47.848689+00:00
-- url     : https://prove2.me/submissions/ded69c83-efc9-414e-880a-94eef69c5cd6

theorem solution (k : Nat) (hk : 3 ≤ k) :
    2 ∣ (2 * (2 * k) - 6) := by
  refine ⟨2 * k - 3, ?_⟩
  omega
