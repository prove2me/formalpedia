-- Prove2me | solution 1 for FunctionalBatchCodes.T08_single_server_recovery_after_translation_f4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:16:22.267531+00:00
-- url     : https://prove2.me/submissions/ad366f64-6f4e-4955-95bc-ab6459410b6c

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ alpha c a : Fin 4,
      alpha ≠ 0 → c ≠ 0 →
      let xh := f4Mul c a
      let sig_coord := f4Mul (f4Mul alpha (f4Inv c)) xh
      let sig_h := alpha
      f4Mul (f4Inv alpha) sig_coord = a ∧ f4Mul (f4Inv alpha) sig_h = 1 := by
  decide
