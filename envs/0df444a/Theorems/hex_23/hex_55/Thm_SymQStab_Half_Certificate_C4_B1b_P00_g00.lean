-- Prove2me | Theorems.hex_23.hex_55.Thm_SymQStab_Half_Certificate_C4_B1b_P00_g00
-- name    : SymQStab.Half.Certificate.C4_B1b_P00_g00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:30.589375+00:00
-- url     : https://prove2.me/theorems/23551a77-1efe-5e87-88a0-cc48c1fe1a5e
-- title:
--   Exact Check 4 witness trees for B1b P00, group 1
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P00.lean#L16-L139

import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

theorem SymQStab.Half.Certificate.C4_B1b_P00_g00 :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16756880 19009759) (.spC (.spC (.lf 16058591 18236297) (.spC (.lf 15744947 17859924) (.spC (.lf 15621939 17721541) (.spC (.spT (.lf 12471723 12471723) (.lf 15591309 17675595)) (.spT (.lf 12397336 12397336) (.lf 15515328 17599614)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12324271 12324271) (.lf 15454994 17524950)) (.spT (.lf 12252493 12252493) (.lf 15379677 17434570))) (.spC (.spT (.lf 12181969 12181969) (.lf 15319819 17374654)) (.spT (.lf 12112666 12112666) (.lf 15260093 17292530)))) (.spC (.spC (.spT (.lf 12044553 12044553) (.lf 15185430 17225376)) (.spT (.lf 11977600 11977600) (.lf 15126228 17151373))) (.spC (.spT (.lf 11911776 11911776) (.lf 15067371 17077787)) (.spT (.lf 11847054 11847054) (.lf 15008628 17011702))))) (.spC (.spC (.spC (.spT (.lf 11783407 11783407) (.lf 14950993 16946588)) (.spT (.lf 11720807 11720807) (.lf 14892704 16873727))) (.spC (.spT (.lf 11659229 11659229) (.lf 14834643 16815694)) (.spT (.lf 11598648 11598648) (.lf 14776808 16750630)))) (.spC (.spC (.spT (.lf 11539040 11539040) (.lf 14719194 16685759)) (.spT (.lf 11480383 11480383) (.lf 14661810 16614028))) (.spC (.spT (.lf 11422652 11422652) (.lf 14611807 16564057)) (.spT (.lf 11365828 11365828) (.lf 14554841 16499970)))))))) (.spC (.lf 32276926 36777156) (.spC (.lf 31016109 35390257) (.spC (.lf 30531482 34784473) (.spC (.lf 30292955 34486314) (.lf 30292955 34486314)))))) (.spC (.lf 55435156 63624110) (.spC (.lf 54244166 62216577) (.spC (.lf 53714438 61580903) (.spC (.lf 53452160 61318625) (.lf 53452160 61318625)))))) (.spC (.lf 101259582 117922551) (.spC (.lf 100072946 116538142) (.spC (.lf 99682036 115951777) (.lf 99682036 115951777))))) (.spC (.lf 191109864 229004979) (.spC (.lf 189990080 227511933) (.lf 189990080 227511933)))) (.spC (.lf 364098844 461710870) (.lf 364098844 461710870))) (.spC (.lf 685351503 972591511) (.lf 685351503 972591511))) (.lf 1248060209 2195676006)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17294794 19605585) (.lf 17294794 19605585)) (.lf 17227499 19521467)) (.spC (.lf 24975752 28423715) (.lf 24975752 28423715))) (.spT (.lf 18170655 18170655) (.lf 20916884 23746795))) (.spC (.spT (.lf 17961280 17961280) (.lf 20714389 23503722)) (.spT (.lf 17758590 17758590) (.lf 20533213 23282286)))) (.spC (.spC (.spT (.lf 17562270 17562270) (.lf 20332955 23081861)) (.spT (.lf 16313154 18460959) (.lf 20174722 22874180))) (.spC (.spT (.lf 16099978 18222987) (.lf 20007739 22677835)) (.spT (.lf 15966920 17997488) (.lf 19842386 22493029))))) (.spC (.spC (.spC (.spT (.lf 15692526 17843324) (.lf 19692581 22304925)) (.spT (.spC (.lf 15555273 17690971) (.lf 15555273 17690971)) (.lf 19520343 22113549))) (.spC (.spT (.spC (.lf 15449231 17550217) (.lf 15449231 17550217)) (.lf 19387270 21942646)) (.spT (.spC (.lf 15329120 17414799) (.lf 15299180 17302525)) (.lf 19236543 21773078)))) (.spC (.spC (.spT (.spC (.lf 15216770 17212607) (.spT (.lf 14069881 14069881) (.lf 15157330 17138306))) (.lf 19095555 21613535)) (.spT (.spC (.lf 15031651 17003422) (.spT (.lf 13919805 13919805) (.lf 15024312 16974064))) (.lf 18956171 21446275))) (.spC (.spT (.spC (.spT (.lf 13846285 13846285) (.lf 14951664 16893850)) (.spT (.lf 13773751 13773751) (.lf 14893087 16820629))) (.lf 18818003 21289675)) (.spT (.spC (.spT (.lf 13702181 13702181) (.lf 14819431 16739179)) (.spT (.lf 13631557 13631557) (.lf 14761824 16667170))) (.lf 18689803 21134003)))))) = true) := by sorry
