-- Prove2me | solution 1 for QuantumIonChannels.T13_rational_witness_t_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:17:34.968741+00:00
-- url     : https://prove2.me/submissions/442fc200-c46a-45b6-b187-a2fcb5ae58bb

theorem solution :
    ((-6 : Int) * (-6) * (-6) - 3 * 46 * ((-6) * (-6)) - 3 * 81 * (-6) + 46 * 81 = 0) ∧
    (54 * ((-6) * (-6) - 2 * 46 * (-6) - 81) = 2 * ((81 + (-6) * (-6)) * (81 + (-6) * (-6)))) := by
  refine ⟨by decide, by decide⟩
