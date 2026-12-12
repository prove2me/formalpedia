-- Prove2me | Theorems.hex_06.hex_c7.Thm_SymQStab_Half_Certificate_C4_B0a_P06_g05
-- name    : SymQStab.Half.Certificate.C4_B0a_P06_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:38.287642+00:00
-- url     : https://prove2.me/theorems/06c706e7-ce69-5ea2-b1d6-78a0f52c7a6c
-- title:
--   Exact Check 4 witness trees for B0a P06, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0a_P06.lean#L676-L739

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

theorem SymQStab.Half.Certificate.C4_B0a_P06_g05 :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10865118 10865118) (.lf 13367285 13367285)) (.spT (.lf 10847924 10847924) (.lf 13349431 13349431))) (.spC (.spT (.lf 15869453 15869453) (.lf 17064786 17173165)) (.spT (.lf 15850938 15850938) (.lf 17048122 17156500)))) (.spT (.spC (.spT (.lf 10830812 10830812) (.lf 13331665 13331665)) (.spT (.lf 10813779 10813779) (.lf 13313986 13313986))) (.spC (.spT (.lf 15832518 15832518) (.lf 17031416 17140944)) (.spT (.lf 15814192 15814192) (.lf 17006480 17116007))))) (.spC (.spT (.lf 22114774 22114774) (.lf 27118446 27118446)) (.spT (.lf 22074665 22074665) (.lf 27075723 27075723)))) (.spT (.spC (.spT (.spC (.spT (.lf 10796826 10796826) (.lf 13296393 13296393)) (.spT (.lf 10779953 10779953) (.lf 13278887 13278887))) (.spC (.spT (.lf 15795960 15795960) (.lf 16989953 17099612)) (.spT (.lf 15777820 15777820) (.lf 16973361 17083020)))) (.spT (.spC (.spT (.lf 10763158 10763158) (.lf 13261465 13261465)) (.spT (.lf 10746440 10746440) (.lf 13244129 13244129))) (.spC (.spT (.lf 15759773 15759773) (.lf 16956672 17065062)) (.spT (.lf 15741818 15741818) (.lf 16940129 17048519))))) (.spC (.spT (.lf 22035002 22035002) (.lf 27033501 27033501)) (.spT (.lf 21995778 21995778) (.lf 26991773 26991773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10729801 10729801) (.lf 13226877 13226877)) (.spT (.lf 10713238 10713238) (.lf 13209709 13209709))) (.spC (.spT (.lf 15723954 15723954) (.lf 16920670 17024686)) (.spT (.lf 15706180 15706180) (.lf 16904162 17008178)))) (.spT (.spC (.spT (.lf 10696752 10696752) (.lf 13192624 13192624)) (.spT (.lf 10680342 10680342) (.lf 13175621 13175621))) (.spC (.spT (.lf 15688496 15688496) (.lf 16887614 16991581)) (.spT (.lf 15670901 15670901) (.lf 16862912 16966879))))) (.spC (.spT (.lf 21956988 21956988) (.lf 26950534 26950534)) (.spT (.lf 21918625 21918625) (.lf 26909776 26909776)))) (.spT (.spC (.spT (.spC (.spT (.lf 10664007 10664007) (.lf 13158701 13158701)) (.spT (.lf 10647747 10647747) (.lf 13141862 13141862))) (.spC (.spT (.lf 15653395 15653395) (.lf 16846684 16955048)) (.spT (.lf 15635977 15635977) (.lf 16830232 16938597)))) (.spT (.spC (.spT (.lf 10631561 10631561) (.lf 13125104 13125104)) (.spT (.lf 10615450 10615450) (.lf 13108426 13108426))) (.spC (.spT (.lf 15618646 15618646) (.lf 16813840 16922157)) (.spT (.lf 15601402 15601402) (.lf 16797428 16905745))))) (.spC (.spT (.lf 21880684 21880684) (.lf 26869492 26869492)) (.spT (.lf 21843160 21843160) (.lf 26829677 26829677)))))) = true) := by sorry
