-- Prove2me | solution 1 for QuantumIonChannels.T14_global_max_dominates_positive_branch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:17:51.846977+00:00
-- url     : https://prove2.me/submissions/8a7cf934-70dc-456e-abff-1c85887cff4b

theorem solution (u_neg u_pos : Int)
    (h1 : 3 * u_neg > 1) (hle : u_neg ≤ u_pos) :
    3 * u_neg - 1 ≤ 3 * u_pos - 1 ∧ 3 * u_neg - 1 > 0 := by
  refine ⟨by omega, by omega⟩
