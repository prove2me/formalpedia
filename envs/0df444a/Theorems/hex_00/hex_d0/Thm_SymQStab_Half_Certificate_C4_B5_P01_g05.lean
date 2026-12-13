-- Prove2me | Theorems.hex_00.hex_d0.Thm_SymQStab_Half_Certificate_C4_B5_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B5_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:44:49.149118+00:00
-- url     : https://prove2.me/theorems/00d0f209-ecf2-55c2-91c6-38a0a55b694e
-- title:
--   Exact Check 4 witness trees for B5 P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B5_P01.lean#L851-L919

import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

theorem SymQStab.Half.Certificate.C4_B5_P01_g05 :
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58469325 81160934) (.lf 67576285 93831487)) (.spT (.lf 58394310 80983579) (.lf 67642277 93666506))) (.spC (.spT (.lf 58394310 80554177) (.lf 67642277 93501331)) (.spT (.lf 58451391 80409278) (.lf 67708399 93369088)))) (.spC (.spC (.spT (.lf 58508250 80297811) (.lf 67774262 93270229)) (.spT (.lf 58594039 80179415) (.lf 67873638 93170853))) (.spC (.spT (.lf 58651288 80067216) (.lf 67939953 93071348)) (.spT (.lf 58471465 79981778) (.lf 68039523 93004968))))) (.spC (.spC (.spC (.spT (.lf 58557124 79928531) (.lf 68139198 92970800)) (.spT (.lf 58642942 79842842) (.lf 68239060 92904225))) (.spC (.spT (.lf 58728957 79790267) (.lf 68339150 92870807)) (.spT (.lf 58843774 79764694) (.lf 68472756 92870807)))) (.spC (.spC (.spT (.lf 58929790 79711987) (.lf 68572847 92837259)) (.spT (.lf 59045000 79686327) (.lf 68706909 92837259))) (.spC (.spT (.lf 58891524 79425287) (.lf 68841234 92870840)) (.spT (.lf 59006659 79399000) (.lf 68975820 92870840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59116738 79400370) (.lf 69104497 92897342)) (.spT (.lf 59232313 79407758) (.lf 69239599 92931117))) (.spC (.spT (.lf 59377037 79408624) (.lf 69408773 92965025)) (.spT (.lf 59221463 79416045) (.lf 69544470 92998949)))) (.spC (.spC (.spT (.lf 59365583 79416418) (.lf 69713712 93032377)) (.spT (.lf 59481645 79457944) (.lf 69850005 93100524))) (.spC (.spT (.lf 59598090 79499533) (.lf 69986748 93168820)) (.spT (.lf 59743807 79534559) (.lf 70157865 93237267))))) (.spC (.spC (.spC (.spT (.lf 59890676 79534672) (.lf 70330336 93271066)) (.spT (.lf 60007765 79576566) (.lf 70467834 93339815))) (.spC (.spT (.lf 60154469 79646244) (.lf 70640110 93443140)) (.spT (.lf 60301402 79681562) (.lf 70812656 93512159)))) (.spC (.spC (.spT (.lf 60419240 79723826) (.lf 70951034 93581449)) (.spT (.lf 60566892 79793994) (.lf 71124423 93685483))) (.spC (.spT (.lf 60715122 79829590) (.lf 71298492 93755077)) (.spT (.lf 60833822 79906908) (.lf 71437883 93859620))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 103871147 144819549) (.lf 121977127 170549099)) (.spT (.lf 104481556 144907283) (.lf 122693937 170788036))) (.spC (.spT (.lf 105197596 145090315) (.lf 123534792 171148435)) (.spT (.lf 105815799 145300164) (.lf 124260755 171511417)))) (.spC (.spC (.spT (.lf 106052527 145545781) (.lf 125112658 171936732)) (.spT (.lf 106728021 145806783) (.lf 125909554 172365830))) (.spC (.spT (.lf 107460996 146118761) (.lf 126774263 172860207)) (.spT (.lf 108145461 146445344) (.lf 127581742 173357118))))) (.spC (.spC (.spC (.spT (.lf 108882113 146756161) (.lf 128450788 173851249)) (.spT (.lf 109628612 147199440) (.lf 129331450 174480293))) (.spC (.spT (.lf 110272872 147545817) (.lf 130091498 174986992)) (.spT (.lf 110773818 147995198) (.lf 130984283 175624696)))) (.spC (.spC (.spT (.lf 111279654 148445965) (.lf 131886997 176265878)) (.spT (.lf 111988094 148850139) (.lf 132726630 176847163))) (.spC (.spT (.lf 112700710 149257584) (.lf 133571212 177432762)) (.spT (.lf 113473389 149718534) (.lf 134486980 178086881)))))) = true) := by sorry
