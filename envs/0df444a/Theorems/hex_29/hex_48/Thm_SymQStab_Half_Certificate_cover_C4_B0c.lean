-- Prove2me | Theorems.hex_29.hex_48.Thm_SymQStab_Half_Certificate_cover_C4_B0c
-- name    : SymQStab.Half.Certificate.cover_C4_B0c
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:38.397423+00:00
-- url     : https://prove2.me/theorems/29482dde-62d3-5d9f-bb91-5e5425cb6690
-- title:
--   Strict compact Cauchy–Schwarz certificate, band 0c
-- statement:
--   On this correlation band, the strict interval checks cover the support region of the two-variable Cauchy–Schwarz comparison in Appendix F.6. Each of the three sections of the support region is tiled by validated rectangles with the released interval endpoints.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0c.lean

import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.Check4Eval YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.cover_C4_B0c : C4BandHolds bandC4_B0c := by sorry
