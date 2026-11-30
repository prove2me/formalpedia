-- Prove2me | Theorems.hex_04.hex_c8.Thm_FD1D_bellman_root_bound_inv
-- name    : FD1D.bellman_root_bound_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:22.747319+00:00
-- url     : https://prove2.me/theorems/04c815a2-ff70-50d5-a027-1bcfce4e1f9f
-- title:
--   FD1 D: bellman root bound inv
-- statement:
--   Root bound in the `h = 1/m` normalization used in the tree proof.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L448-L455
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L448-L455

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.bellman_root_bound_inv
    {m y : ℝ} (hm : 0 < m) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -1 / (3 * m ^ 2) ≤ B (1 / m) 0 y := by sorry
