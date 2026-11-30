-- Prove2me | Theorems.hex_2f.hex_be.Thm_FD1D_bellmanPolynomial_nonnegative_closed
-- name    : FD1D.bellmanPolynomial_nonnegative_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:23.053806+00:00
-- url     : https://prove2.me/theorems/2fbe331f-efa1-48e1-85ff-cc67d64806ac
-- title:
--   FD1 D: bellman Polynomial nonnegative closed
-- statement:
--   The four charts cover the full closed normalized domain.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L166-L271
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L166-L271

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.bellmanPolynomial_nonnegative_closed
    {s r v : ℝ}
    (_hs : 0 ≤ s) (hrLower : -s ≤ r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2) :
    0 ≤ bellmanPolynomial s r v := by sorry
