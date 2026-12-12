-- Prove2me | Theorems.hex_46.hex_8e.Thm_SymQStab_Half_Certificate_C4_B1a_P04_g04
-- name    : SymQStab.Half.Certificate.C4_B1a_P04_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:57.665478+00:00
-- url     : https://prove2.me/theorems/468eef4d-ccbe-5dd9-9c1b-65177d87d91e
-- title:
--   Exact Check 4 witness trees for B1a P04, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P04.lean#L931-L994

import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C4_B1a_P04_g04 :
    (evalC4Tree fn4_B1a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10820123 10820123) (.lf 11720549 12424920)) (.spT (.lf 10803825 10803825) (.lf 11703355 12401995))) (.lf 17172046 17172046)) (.spT (.spC (.spT (.lf 10787601 10787601) (.lf 11693740 12392628)) (.spT (.lf 10771451 10771451) (.lf 11670967 12369855))) (.lf 17136806 17136806))) (.spC (.spT (.lf 22260111 22260111) (.lf 24020993 25507746)) (.spT (.lf 22222637 22222637) (.lf 23985840 25460876)))) (.spT (.spC (.spT (.spC (.spT (.lf 10755374 10755374) (.lf 11653863 12354579)) (.spT (.lf 10739369 10739369) (.lf 11642504 12331862))) (.lf 17101923 17101923)) (.spT (.spC (.spT (.lf 10723437 10723437) (.lf 11631101 12322429)) (.spT (.lf 10707575 10707575) (.lf 11608429 12299756))) (.lf 17067393 17067393))) (.spC (.spT (.lf 22185572 22185572) (.lf 23939010 25415364)) (.spT (.lf 22148909 22148909) (.lf 23915655 25380331))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10691785 10691785) (.lf 11591507 12279018)) (.spT (.lf 10676066 10676066) (.lf 11580198 12267709))) (.lf 17033210 17033210)) (.spT (.spC (.spT (.lf 10660417 10660417) (.lf 11563193 12251079)) (.spT (.lf 10644837 10644837) (.lf 11551912 12234157))) (.lf 16999370 16999370))) (.spC (.spT (.lf 22112644 22112644) (.lf 23873176 25336632)) (.spT (.lf 22076771 22076771) (.lf 23838171 25301627)))) (.spT (.spC (.spT (.spC (.spT (.lf 10629327 10629327) (.lf 11535012 12219328)) (.spT (.lf 10613885 10613885) (.lf 11518124 12202439))) (.lf 16965868 16965868)) (.spT (.spC (.spT (.lf 10598512 10598512) (.lf 11506796 12184641)) (.spT (.lf 10583207 10583207) (.lf 11489948 12167793))) (.lf 16932701 16932701))) (.spC (.spT (.lf 22041285 22041285) (.lf 23810795 25259015)) (.spT (.lf 22006181 22006181) (.lf 23776001 25212623)))))) = true) := by sorry
