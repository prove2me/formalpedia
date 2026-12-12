-- Prove2me | Theorems.hex_3e.hex_c8.Thm_SymQStab_Half_Certificate_YTabValid4
-- name    : SymQStab.Half.Certificate.YTabValid4
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:07:06.722424+00:00
-- url     : https://prove2.me/theorems/3ec8ae73-daf3-5061-ae7f-f47d0211753f
-- title:
--   Gaussian profile lookup validity, tier 2, cells 0–347
-- statement:
--   The Gaussian-profile lookup table uses piecewise Taylor certificates. Let $Y_{2,0,348}(i)$ be the table entry selected by the index $i$ in the half-table with cells numbered from 0 through 347. For every natural number $i$, the entry satisfies the interval validity predicate. This validates one half of a lookup tier used for the compact Cauchy–Schwarz region in Appendix F.6.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/YTabValid4.lean

import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.YTable

theorem SymQStab.Half.Certificate.YTabValid4 (idx : Nat) : YCellValid (yt2_0_348 idx) := by sorry
