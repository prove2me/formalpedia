-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_cartan_berger_sector_d_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:30:51.621328+00:00
-- url     : https://prove2.me/submissions/7838bd78-dc82-4d64-95ea-400d73b1812b

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N lam k : Int) :
    let m11 := N * N * (N + 2) - 2 * k * N * N
    let m12 := N * N * (N - 1) - 2 * k * N * (N - 1)
    let m22 := (N - 1) * (N * N - 2 * N + 2) + 2 * N * (N - 1) * lam + (N + 2) * lam * lam
               - 2 * k * ((N - 1) * (N - 1) + N * lam)
    m11 * m22 - m12 * m12 = N * N * suNCartanBergerPoly N lam k := by
  unfold suNCartanBergerPoly
  grind
