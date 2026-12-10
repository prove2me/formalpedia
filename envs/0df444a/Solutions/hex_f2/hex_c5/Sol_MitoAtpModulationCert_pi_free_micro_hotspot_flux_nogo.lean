-- Prove2me | solution 1 for MitoAtpModulationCert.pi_free_micro_hotspot_flux_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:59:47.422857+00:00
-- url     : https://prove2.me/submissions/18499cef-ec21-45dc-838c-e4d96185024d

theorem solution (kappa_th dT R I_micro : Int)
    (_hR : 0 < R) (hDef : I_micro * R = 4 * kappa_th * dT) :
    4 * kappa_th * dT = I_micro * R /\
    4 * 3 * 153 * 2000000 = 5 * 100 * 7344000 /\
    7340000 < 7344000 := by
  exact ⟨hDef.symm, rfl, by decide⟩
