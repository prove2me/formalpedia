-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm18_sld_anisotropy_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:40:08.261856+00:00
-- url     : https://prove2.me/submissions/3a169f57-aaf4-498b-9b5c-0b46050842ee

theorem solution (g Om : Int) :
    (g * g + 4 * Om * Om) - g * g = 4 * Om * Om /\
    (g * g + 4 * Om * Om) * (g * g + 4 * Om * Om) - (4 * Om * Om) * (4 * Om * Om)
    = g * g * (g * g + 8 * Om * Om) := by
  refine ⟨by grind, by grind⟩
