-- Prove2me | Theorems.hex_1e.hex_6c.Thm_SymQStab_Half_Certificate_check2Bands
-- name    : SymQStab.Half.Certificate.check2Bands
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:37.109394+00:00
-- url     : https://prove2.me/theorems/1e6cacfb-331a-5220-ae48-bb05181b7329
-- title:
--   Two-point inequality certificate for all correlation bands
-- statement:
--   Each of the 19 correlation bands has a validated cover for the interval checks used in the two-point comparison of Appendix F.4.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Check2All.lean

import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert.KernelEval YuHalf.Cert.Check2Eval YuHalf.Cert

theorem SymQStab.Half.Certificate.check2Bands (i : Fin 19) :
    C2BandHolds (allBands.get (i.cast rfl)) := by sorry
