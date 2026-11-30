-- Prove2me | Theorems.hex_29.hex_ac.Thm_FD1D_bellman_nonpositive
-- name    : FD1D.bellman_nonpositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:54.739214+00:00
-- url     : https://prove2.me/theorems/29acc931-6c34-4481-908a-570f74cca5a6
-- title:
--   FD1 D: bellman nonpositive
-- statement:
--   The sign argument used at terminal nodes: if `t = hr`, `r ≤ y ≤ 1`, and
--   `r ≤ 1/2`, then the Bellman value is nonpositive.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L387-L404
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L387-L404

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.bellman_nonpositive
    {h r y : ℝ}
    (hh : 0 ≤ h) (hr : r ≤ 1 / 2)
    (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hry : r ≤ y) :
    B h (h * r) y ≤ 0 := by sorry
