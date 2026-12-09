-- Prove2me | solution 1 for HybridK4BurgersCerts.cert_thm1_wilson_univ_and_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:30:29.659329+00:00
-- url     : https://prove2.me/submissions/d23da613-6173-46ec-be99-c4b9bc55bd27

import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts

theorem solution :
    checkAllNat 23 (fun i =>
      let N := i + 3
      (2 * N * N == (2 * N * N - 3) + 3)
      && (N * N * N + N + 6 == 4 * N * N + (N - 2) * (N - 3) * (N + 1))) = true := by
  rfl
