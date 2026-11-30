-- Prove2me | Theorems.hex_37.hex_d0.Thm_FD1D_localBellmanGap_nonnegative
-- name    : FD1D.localBellmanGap_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:31.68233+00:00
-- url     : https://prove2.me/theorems/37d0494b-3553-4000-a0c6-6bb9f99d9997
-- title:
--   FD1 D: local Bellman Gap nonnegative
-- statement:
--   Canonical normalized form of the full deterministic local lemma (7).
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L331-L339
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L331-L339

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.localBellmanGap_nonnegative
    {h s r v w : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2)
    (hw : w ^ 2 = normalizedW s v) :
    0 ≤ localBellmanGap h s r v w := by sorry
