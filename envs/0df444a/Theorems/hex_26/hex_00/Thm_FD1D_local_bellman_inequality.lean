-- Prove2me | Theorems.hex_26.hex_00.Thm_FD1D_local_bellman_inequality
-- name    : FD1D.local_bellman_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:37.953705+00:00
-- url     : https://prove2.me/theorems/2600b750-0588-5788-9030-0224e038553c
-- title:
--   FD1 D: local bellman inequality
-- statement:
--   A reusable form of (7).  Callers need only provide the normalized identities
--   for their parent and two children.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L345-L375
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L345-L375

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.local_bellman_inequality
    {h t y hL hR tL tR yL yR ZL ZR s r v w : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2)
    (hw : w ^ 2 = normalizedW s v)
    (ht : t = h * r)
    (hy : y = (s + r) / (s + 1))
    (hhL : hL = h * (1 + v + w))
    (hhR : hR = h * (1 + v - w))
    (htL : tL = h * (r / 2 + w))
    (htR : tR = h * (r / 2 - w))
    (hyL : yL = (s + r) / (s + 2 + 2 * v))
    (hyR : yR = (s + r) / (s + 2 + 2 * v))
    (hZL : ZL = yL * hL) (hZR : ZR = yR * hR) :
    (tL * ZL + tR * ZR) / 2 +
        (B hL tL yL + B hR tR yR) / 2 - B h t y ≥
      (1 / 100 : ℝ) * ((hL ^ 2 + hR ^ 2) / 2 - h ^ 2) := by sorry
