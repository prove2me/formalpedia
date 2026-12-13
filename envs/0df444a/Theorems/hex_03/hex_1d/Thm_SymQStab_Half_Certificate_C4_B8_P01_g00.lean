-- Prove2me | Theorems.hex_03.hex_1d.Thm_SymQStab_Half_Certificate_C4_B8_P01_g00
-- name    : SymQStab.Half.Certificate.C4_B8_P01_g00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:39.851767+00:00
-- url     : https://prove2.me/theorems/031d8280-310c-593f-8175-b79189b9fd04
-- title:
--   Exact Check 4 witness trees for B8 P01, group 1
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B8_P01.lean#L16-L139

import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

theorem SymQStab.Half.Certificate.C4_B8_P01_g00 :
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15663287 26653285) (.lf 19655889 33563559)) (.spT (.lf 15434215 26438119) (.lf 19560194 33314750))) (.spC (.spT (.lf 15495817 26097515) (.lf 19445731 33085825)) (.spT (.lf 15269122 25885183) (.lf 19350967 32839437)))) (.spC (.spC (.spT (.lf 15180368 25700275) (.lf 19238486 32614106)) (.spT (.lf 15106462 25378307) (.lf 19144823 32408046))) (.spC (.spT (.lf 14883975 25188406) (.lf 19051487 32183874)) (.spT (.lf 14825947 24937293) (.lf 18977213 31979618))))) (.spC (.spC (.spC (.spT (.lf 14755014 24752791) (.lf 18886418 31761423)) (.spT (.lf 14624002 24522550) (.lf 18812787 31577345))) (.spC (.spT (.spC (.lf 14552790 24355277) (.lf 14552790 24355277)) (.lf 18721177 31375718)) (.spT (.spC (.lf 14481801 24134104) (.lf 14481801 24134104)) (.lf 18629854 31193073)))) (.spC (.spC (.spT (.spC (.lf 14366671 23990640) (.lf 14338612 23920490)) (.lf 18575090 31028858)) (.spT (.spC (.lf 14296727 23771833) (.spT (.lf 12126999 20225356) (.lf 14240880 23729948))) (.lf 18484657 30847990))) (.spC (.spT (.spC (.spT (.lf 12091494 20090432) (.lf 14199185 23640228)) (.spT (.lf 12055931 20017348) (.lf 14157423 23556703))) (.lf 18430537 30667826)) (.spT (.spC (.spT (.lf 12016251 19936919) (.lf 14110826 23464626)) (.spT (.lf 11937859 19861424) (.lf 14083373 23382267))) (.lf 18358753 30506312)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11904938 19735919) (.lf 14044535 23301914)) (.spT (.lf 11870162 19657446) (.lf 14003509 23213024))) (.lf 18290297 30334089)) (.spT (.spC (.spT (.lf 11835431 19583994) (.lf 13962536 23129169)) (.spT (.lf 11800791 19512638) (.lf 13921670 23047438))) (.lf 18218990 30191475))) (.spC (.spT (.spC (.spT (.lf 11717832 19385890) (.lf 13887801 22966339)) (.spT (.lf 11683469 19314937) (.lf 13847074 22884886))) (.lf 18156900 30031727)) (.spT (.spC (.spT (.lf 11652330 19244475) (.lf 13810169 22804909)) (.spT (.lf 11623937 19172389) (.lf 13776518 22724148))) (.lf 18094931 29890084)))) (.spC (.spC (.spT (.spC (.spT (.lf 11603651 19112543) (.lf 13752475 22658103)) (.spT (.lf 11558588 19039525) (.lf 13699067 22571316))) (.lf 18041881 29739850)) (.spT (.spC (.spT (.lf 11536024 18968777) (.lf 13672324 22493673)) (.spT (.lf 11502325 18905853) (.lf 13632386 22420453))) (.lf 17989127 29607965))) (.spC (.spT (.spC (.spT (.lf 11421144 18788843) (.lf 13599129 22347991)) (.spT (.lf 11393301 18724585) (.lf 13565977 22275055))) (.lf 17918994 29467698)) (.spT (.spC (.spT (.lf 11365507 18607857) (.lf 13532883 22202529)) (.spT (.lf 11337745 18543915) (.lf 13499827 22129807))) (.lf 17866548 29327843))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11301602 18486211) (.lf 13456791 22060671)) (.spT (.lf 11227109 18421042) (.lf 13430560 21988534))) (.lf 17814628 29188928)) (.spT (.spC (.spT (.lf 11199747 18309606) (.lf 13397828 21920739)) (.spT (.lf 11172417 18239953) (.lf 13365134 21842275))) (.lf 17762539 29067386))) (.spC (.spT (.spC (.spT (.lf 11150606 18247043) (.lf 13339043 21790226)) (.spT (.lf 11076803 18136770) (.lf 13312965 21725030))) (.lf 17710534 28946013)) (.spT (.spC (.spT (.lf 11098242 18078738) (.lf 13276402 21657144)) (.spT (.lf 11071187 17970996) (.lf 13244036 21592412))) (.lf 17675977 28825063)))) (.spC (.spC (.spT (.spC (.spT (.lf 11049570 17914475) (.lf 13218177 21528820)) (.spT (.lf 11022607 17858784) (.lf 13185922 21464310))) (.lf 17615635 28695924)) (.spT (.spC (.spT (.lf 10949692 17802568) (.lf 13160193 21401058)) (.spT (.lf 10871626 17746986) (.lf 13128001 21336674))) (.lf 17581263 28592808))) (.spC (.spT (.spC (.spT (.lf 10845174 17697747) (.lf 13096059 21278701)) (.spT (.lf 10823909 17640572) (.lf 13070381 21214505))) (.lf 17529889 28472974)) (.spT (.spC (.spT (.lf 10811002 17538447) (.lf 13054794 21159112)) (.spT (.lf 10779513 17485620) (.lf 13016771 21095740))) (.lf 17487154 28361863)))))) = true) := by sorry
