-- Prove2me | solution 1 for MitoAtpModulationCert.first_law_stoichiometric_photon_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:58:11.714642+00:00
-- url     : https://prove2.me/submissions/c8493352-2e7d-4ea3-9bc7-99653200be9c

theorem solution :
    2 * 2591 = 5182 /\
    2 * 1468 = 2936 /\
    4 * 2591 > 7 * 1468 /\
    2591 < 2 * 1468 /\
    100 * 2591 > 176 * 1468 := by
  exact ⟨rfl, rfl, by decide, by decide, by decide⟩
