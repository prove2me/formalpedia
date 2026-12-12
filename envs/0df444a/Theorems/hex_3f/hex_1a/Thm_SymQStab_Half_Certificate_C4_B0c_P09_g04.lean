-- Prove2me | Theorems.hex_3f.hex_1a.Thm_SymQStab_Half_Certificate_C4_B0c_P09_g04
-- name    : SymQStab.Half.Certificate.C4_B0c_P09_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:30:03.539079+00:00
-- url     : https://prove2.me/theorems/3f1a40f0-3a64-506b-a8a2-ffdd1d10a415
-- title:
--   Exact Check 4 witness trees for B0c P09, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0c_P09.lean#L931-L949

import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

theorem SymQStab.Half.Certificate.C4_B0c_P09_g04 :
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 368789281 389108899) (.lf 368789281 389108899)) (.lf 445090512 474947783)) (.spT (.spC (.lf 373512691 392972510) (.lf 373512691 392972510)) (.lf 450791179 479105824))) (.spC (.spT (.lf 521652240 559236647) (.lf 558757211 601798231)) (.spT (.lf 528320361 564186766) (.lf 565899634 607292402)))) (.spT (.spC (.spT (.lf 379102545 396971164) (.lf 457537554 484393518)) (.spT (.lf 384231062 402868557) (.lf 464728714 490835064))) (.spC (.spT (.lf 535759591 570547221) (.lf 575071092 614351464)) (.spT (.lf 546125717 578855922) (.lf 584971479 622271774))))) = true) := by sorry
