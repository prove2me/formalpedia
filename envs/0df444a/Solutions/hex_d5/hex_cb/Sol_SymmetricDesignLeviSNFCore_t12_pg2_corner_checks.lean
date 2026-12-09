-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t12_pg2_corner_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:48:59.974818+00:00
-- url     : https://prove2.me/submissions/54e5a8cf-3f77-4cb9-8ce1-7773698f358c

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution :
    5 * 7 - 2 * 3 - 2 = 27 ∧ 7 - 2 * 3 + 2 = 3 ∧
    5 * 13 - 2 * 4 - 2 = 55 ∧ 13 - 2 * 4 + 2 = 7 ∧
    5 * 21 - 2 * 5 - 2 = 93 ∧ 21 - 2 * 5 + 2 = 13 ∧
    5 * 31 - 2 * 6 - 2 = 141 ∧ 31 - 2 * 6 + 2 = 21 := by decide
