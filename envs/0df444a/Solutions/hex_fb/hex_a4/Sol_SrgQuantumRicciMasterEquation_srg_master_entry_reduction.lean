-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.srg_master_entry_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:54:27.956769+00:00
-- url     : https://prove2.me/submissions/b59be2cb-9609-4586-9c97-399c1cbfbb45

theorem solution (k lam mu a1 a2 : Int) :
    -- 1. Diagonal: bare = (2 + 2k + lam)/4, q2 = (k - 1 - lam)/mu
    (2 + 2 * k + lam) * mu - 4 * (k - 1 - lam)
      = 4 * lam + (2 * k + lam) * mu - 4 * k + 4 * mu + 4 - 2 * mu ∧
    -- 2. Adjacent: bare = -1/2, q2 = (lam - 1 - a1)/mu
    (-2) * mu - 4 * (lam - 1 - a1) = 4 * (a1 - lam) + 4 - 2 * mu ∧
    -- 3. Non-adjacent: bare = +1/2, q2 = (mu - 1 - a2)/mu
    2 * mu - 4 * (mu - 1 - a2) = 4 * a2 + 4 - 2 * mu := by
  refine ⟨?_, ?_, ?_⟩ <;> grind
