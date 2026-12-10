-- Prove2me | solution 1 for MitoUscDressedThermoCert.bare_virtual_energy_equals_zpe_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:38:58.803692+00:00
-- url     : https://prove2.me/submissions/82da054f-1a7c-4e95-a32e-60070714bd9f

theorem solution (S w0 : Int) :
    (S - 2 * w0) = (S - 2 * w0) /\
    2 * (S - 2 * w0) = (S - 2 * w0) + (S - 2 * w0) := by
  exact ⟨rfl, by omega⟩
