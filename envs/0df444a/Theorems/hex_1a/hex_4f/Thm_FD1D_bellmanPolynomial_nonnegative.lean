-- Prove2me | Theorems.hex_1a.hex_4f.Thm_FD1D_bellmanPolynomial_nonnegative
-- name    : FD1D.bellmanPolynomial_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:16.897739+00:00
-- url     : https://prove2.me/theorems/1a4fe2d2-01e9-594b-bff1-9c8bd2ccbc1c
-- title:
--   FD1 D: bellman Polynomial nonnegative
-- statement:
--   Polynomial nonnegativity on the (strict-lower-bound) physical domain.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L274-L279
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L274-L279

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.bellmanPolynomial_nonnegative
    {s r v : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2) :
    0 ≤ bellmanPolynomial s r v := by sorry
