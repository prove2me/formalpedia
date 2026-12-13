-- Prove2me | Theorems.hex_37.hex_de.Thm_SymQStab_Half_Certificate_C4_B0a_P00_g00
-- name    : SymQStab.Half.Certificate.C4_B0a_P00_g00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:13.418353+00:00
-- url     : https://prove2.me/theorems/37de5867-f740-511f-84d4-80dd347170a1
-- title:
--   Exact Check 4 witness trees for B0a P00, group 1
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0a_P00.lean#L16-L164

import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

theorem SymQStab.Half.Certificate.C4_B0a_P00_g00 :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17313023 17397767) (.spC (.spC (.lf 16587795 16672538) (.spC (.lf 16296212 16380956) (.spC (.lf 16137070 16221813) (.spC (.spT (.lf 12103552 12103552) (.lf 16097580 16182262)) (.spT (.lf 12031360 12031360) (.lf 16026942 16111624)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11960452 11960452) (.lf 15966571 16036168)) (.spT (.lf 11890793 11890793) (.lf 15896611 15966208))) (.spC (.spT (.lf 11822351 11822351) (.lf 15811239 15896292)) (.spT (.lf 11755094 11755094) (.lf 15765008 15834650)))) (.spC (.spC (.spT (.lf 11688992 11688992) (.lf 15688608 15765866)) (.spT (.lf 11624015 11624015) (.lf 15627444 15697057))) (.spC (.spT (.lf 11560135 11560135) (.lf 15566518 15636160)) (.spT (.lf 11497323 11497323) (.lf 15505830 15575472))))) (.spC (.spC (.spC (.spT (.lf 11435555 11435555) (.lf 15438162 15507804)) (.spT (.lf 11374803 11374803) (.lf 15377974 15447616))) (.spC (.spT (.lf 11315042 11315042) (.lf 15318020 15387663)) (.spT (.lf 11256250 11256250) (.lf 15258301 15327943)))) (.spC (.spC (.spT (.lf 11198402 11198402) (.lf 15198970 15275947)) (.spT (.lf 11141476 11141476) (.lf 15154529 15216692))) (.spC (.spT (.lf 11085450 11085450) (.lf 15095375 15157610)) (.spT (.lf 11030303 11030303) (.lf 15036523 15106115)))))))) (.spC (.lf 33336035 33663180) (.spC (.lf 32033846 32360991) (.spC (.lf 31533317 31797896) (.spC (.lf 31286963 31582336) (.spC (.lf 31164749 31460121) (.lf 31164749 31460121))))))) (.spC (.lf 57236839 58223195) (.spC (.lf 55951246 56881706) (.spC (.lf 55459487 56389947) (.spC (.lf 55188688 56119149) (.lf 55188688 56119149)))))) (.spC (.lf 104489992 107858965) (.spC (.lf 103265500 106532432) (.spC (.lf 102761274 106028206) (.lf 102761274 106028206))))) (.spC (.lf 197066166 209358020) (.spC (.lf 195911482 208010888) (.lf 195911482 208010888)))) (.spC (.lf 374659982 421540910) (.lf 374659982 421540910))) (.spC (.lf 702645050 886443210) (.lf 702645050 886443210))) (.lf 1275165460 2012858194)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17852813 17946823) (.lf 17852813 17946823)) (.lf 17800662 17894673)) (.spC (.lf 25806702 25985883) (.lf 25806702 25985883))) (.spT (.lf 17634248 17634248) (.lf 21591790 21728386))) (.spC (.spT (.spC (.lf 17389716 17484835) (.lf 17389716 17484835)) (.lf 21402727 21518748)) (.spT (.spC (.lf 17179487 17274891) (.lf 17179487 17274891)) (.lf 21194933 21331734)))) (.spC (.spC (.spT (.spC (.lf 17003881 17079951) (.lf 17003881 17079951)) (.lf 21028955 21146096)) (.spT (.spC (.lf 16798122 16884798) (.lf 16798122 16884798)) (.lf 20824790 20952140))) (.spC (.spT (.spC (.lf 16651528 16708113) (.spT (.lf 14620250 14620250) (.lf 16602744 16675591))) (.lf 20643056 20780278)) (.spT (.spC (.spT (.lf 14533173 14533173) (.lf 16506083 16591267)) (.spT (.lf 14447386 14447386) (.lf 16425604 16502741))) (.lf 20482410 20599551))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14362860 14362860) (.lf 16340584 16417125)) (.spT (.lf 14279567 14279567) (.lf 16253202 16337686))) (.lf 20316521 20432781)) (.spT (.spC (.spT (.lf 14197479 14197479) (.lf 16181904 16252931)) (.spT (.lf 14116572 14116572) (.lf 16103121 16174148))) (.lf 20148616 20274753))) (.spC (.spT (.spC (.spT (.lf 14036819 14036819) (.lf 16016810 16094099)) (.spT (.lf 13958195 13958195) (.lf 15938831 16016121))) (.lf 19991813 20108149)) (.spT (.spC (.spT (.lf 13880678 13880678) (.lf 15861080 15938806)) (.spT (.lf 13804243 13804243) (.lf 15783860 15853864))) (.lf 19845958 19962294)))) (.spC (.spC (.spT (.spC (.spT (.lf 13728868 13728868) (.lf 15707202 15777339)) (.spT (.lf 13654531 13654531) (.lf 15645905 15716043))) (.lf 19691768 19808178)) (.spT (.spC (.spT (.lf 13581211 13581211) (.lf 15561530 15632527)) (.spT (.lf 13508886 13508886) (.lf 15493410 15564407))) (.lf 19548033 19664443))) (.spC (.spT (.spC (.spT (.lf 13437536 13437536) (.lf 15425553 15487277)) (.spT (.lf 13367143 13367143) (.lf 15350379 15427138))) (.lf 19414994 19521822)) (.spT (.spC (.spT (.lf 13297686 13297686) (.lf 15282133 15359258)) (.spT (.lf 13229147 13229147) (.lf 15222727 15285001))) (.lf 19273347 19380175)))))) = true) := by sorry
