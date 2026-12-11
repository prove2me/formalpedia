-- Prove2me | solution 1 for AirrF39SrgSedentariness.cocktail_rational_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:34:45.61031+00:00
-- url     : https://prove2.me/submissions/f176c12e-e69c-4d79-aef5-e6fa8791d244

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution (a b p q : Nat) (hab : a ≤ b) (hle : 10 * p ≤ q) :
    (3600 * b + 1800 * a ≥ 1800 * b + 2578 * a) ∧
    (400 * q ≥ 560 * p + 344 * q) ∧
    (500 * (157 * 2940000 - 3869893) > 111 * 2058000000 ∧ 42 * 111 * 111 > 2 * 500 * 500) :=
  ⟨by omega, by omega, ⟨by omega, by omega⟩⟩
