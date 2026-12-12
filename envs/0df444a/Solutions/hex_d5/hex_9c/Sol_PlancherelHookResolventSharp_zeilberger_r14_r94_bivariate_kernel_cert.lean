-- Prove2me | solution 1 for PlancherelHookResolventSharp.zeilberger_r14_r94_bivariate_kernel_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:14:03.789215+00:00
-- url     : https://prove2.me/submissions/e2643465-14c2-4a64-9126-6fb496f0e8c5

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution :
    checkGrid8x5Nat checkR14ZeilbergerNat = true ∧
    checkGrid8x5Nat checkR94ZeilbergerNat = true := by
  decide
