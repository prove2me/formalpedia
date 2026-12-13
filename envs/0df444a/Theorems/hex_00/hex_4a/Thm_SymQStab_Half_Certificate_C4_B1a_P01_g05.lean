-- Prove2me | Theorems.hex_00.hex_4a.Thm_SymQStab_Half_Certificate_C4_B1a_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B1a_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:54.799746+00:00
-- url     : https://prove2.me/theorems/004a2c7e-ade7-527c-a470-443ff607f7d1
-- title:
--   Exact Check 4 witness trees for B1a P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P01.lean#L796-L924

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

theorem SymQStab.Half.Certificate.C4_B1a_P01_g05 :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10819506 10819506) (.lf 11610622 12404534)) (.spT (.lf 10799393 10799393) (.lf 11587923 12381835))) (.lf 16780201 16780201)) (.spT (.spC (.spT (.lf 10779377 10779377) (.lf 11571010 12365312)) (.spT (.lf 10759459 10759459) (.lf 11559688 12342668))) (.lf 16744538 16744538))) (.spC (.spT (.lf 21556812 21556812) (.lf 23115072 24753774)) (.spT (.lf 21524644 21524644) (.lf 23092488 24719898)))) (.spT (.spC (.spT (.spC (.spT (.lf 10739637 10739637) (.lf 11537138 12323876)) (.spT (.lf 10719912 10719912) (.lf 11514538 12301277))) (.lf 16709254 16709254)) (.spT (.spC (.spT (.lf 10700282 10700282) (.lf 11503370 12279310)) (.spT (.lf 10680746 10680746) (.lf 11480837 12256776))) (.lf 16674343 16674343))) (.spC (.spT (.lf 21492847 21492847) (.lf 23058727 24687219)) (.spT (.lf 21461415 21461415) (.lf 23024966 24664711))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10661305 10661305) (.lf 11457155 12243759)) (.spT (.lf 10641956 10641956) (.lf 11446021 12221491))) (.lf 16639799 16639799)) (.spT (.spC (.spT (.lf 10622700 10622700) (.lf 11429156 12205025)) (.spT (.lf 10603536 10603536) (.lf 11406942 12182811))) (.lf 16605617 16605617))) (.spC (.spT (.lf 21430343 21430343) (.lf 22995589 24620875)) (.spT (.lf 21399626 21399626) (.lf 22973088 24598374)))) (.spT (.spC (.spT (.spC (.spT (.lf 10584463 10584463) (.lf 11391933 12161366)) (.spT (.lf 10565481 10565481) (.lf 11369770 12144743))) (.lf 16571793 16571793)) (.spT (.spC (.spT (.lf 10546589 10546589) (.lf 11358656 12129694)) (.spT (.lf 10527786 10527786) (.lf 11336557 12107595))) (.lf 16538319 16538319))) (.spC (.spT (.lf 21369258 21369258) (.lf 22950780 24567905)) (.spT (.lf 21339234 21339234) (.lf 22917144 24523057)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10509072 10509072) (.lf 11327052 12091718)) (.spT (.lf 10490445 10490445) (.lf 11305015 12069681))) (.lf 16505193 16505193)) (.spT (.spC (.spT (.lf 10471906 10471906) (.lf 11281041 12047805)) (.spT (.lf 10453454 10453454) (.lf 11269992 12031231))) (.lf 16472408 16472408))) (.spC (.spT (.lf 21309549 21309549) (.lf 22888569 24503057)) (.spT (.lf 21280199 21280199) (.lf 22866151 24480639)))) (.spT (.spC (.spT (.spC (.spT (.lf 10435088 10435088) (.lf 11250024 12012551)) (.spT (.lf 10416808 10416808) (.lf 11233561 11990600))) (.lf 16439960 16439960)) (.spT (.spC (.spT (.lf 10398613 10398613) (.lf 11217225 11975851)) (.spT (.lf 10380502 10380502) (.lf 11200810 11953964))) (.lf 16407844 16407844))) (.spC (.spT (.lf 21251178 21251178) (.lf 22843963 24448521)) (.spT (.lf 21222482 21222482) (.lf 22821611 24426169))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10362474 10362474) (.lf 11184370 11938262)) (.spT (.lf 10344530 10344530) (.lf 11167995 11916428))) (.lf 16376055 16376055)) (.spT (.spC (.spT (.lf 10326669 10326669) (.lf 11151694 11900446)) (.spT (.lf 10308890 10308890) (.lf 11135350 11878654))) (.lf 16344589 16344589))) (.spC (.spT (.lf 21194105 21194105) (.lf 22788256 24391585)) (.spT (.lf 21166045 21166045) (.lf 22765980 24369309)))) (.spT (.spC (.spT (.spC (.spT (.lf 10291192 10291192) (.lf 11119044 11865708)) (.spT (.lf 10273575 10273575) (.lf 11102733 11843959))) (.lf 16313441 16313441)) (.spT (.spC (.spT (.lf 10256038 10256038) (.lf 11082799 11829923)) (.spT (.lf 10238582 10238582) (.lf 11066612 11808340))) (.lf 16282607 16282607))) (.spC (.spT (.lf 21138295 21138295) (.lf 22743802 24330160)) (.spT (.lf 21110852 21110852) (.lf 22721591 24296844)))))) = true) := by sorry
