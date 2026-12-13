-- Prove2me | Theorems.hex_3b.hex_15.Thm_SymQStab_Half_Certificate_C4_B2b_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B2b_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:28.906611+00:00
-- url     : https://prove2.me/theorems/3b15a8a1-69f5-5828-b8ed-03e04329e502
-- title:
--   Exact Check 4 witness trees for B2b P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B2b_P01.lean#L836-L849

import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

theorem SymQStab.Half.Certificate.C4_B2b_P01_g05 :
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 586808687 819074454) (.lf 647513034 917719018)) (.lf 659098754 928017436)) (.spC (.lf 888876302 1339198310) (.lf 888876302 1339198310))) (.spT (.spC (.lf 685770012 953695034) (.lf 685770012 953695034)) (.lf 812764458 1163235871))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1111169528 1780195752) (.lf 1215638458 2012876551)) (.lf 1249813033 2045830606)) (.spC (.lf 1658842753 3068404905) (.lf 1658842753 3068404905))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) := by sorry
