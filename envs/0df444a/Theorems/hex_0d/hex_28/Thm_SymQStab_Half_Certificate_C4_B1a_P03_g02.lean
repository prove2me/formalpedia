-- Prove2me | Theorems.hex_0d.hex_28.Thm_SymQStab_Half_Certificate_C4_B1a_P03_g02
-- name    : SymQStab.Half.Certificate.C4_B1a_P03_g02
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:00.844676+00:00
-- url     : https://prove2.me/theorems/0d281440-3839-5734-b5d9-9049cc989246
-- title:
--   Exact Check 4 witness trees for B1a P03, group 3
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P03.lean#L406-L534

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

theorem SymQStab.Half.Certificate.C4_B1a_P03_g02 :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10342431 10342431) (.lf 11386198 12017662)) (.spT (.lf 10327114 10327114) (.lf 11375100 12006565))) (.lf 16689163 17628413)) (.spT (.spC (.spT (.lf 10311863 10311863) (.lf 11363937 11985194)) (.spT (.lf 10296679 10296679) (.lf 11347324 11974118))) (.lf 16711327 17650255))) (.spC (.spT (.lf 22676305 22676305) (.lf 24680493 26097929)) (.spT (.lf 22657041 22657041) (.lf 24680493 26097929)))) (.spT (.spC (.spT (.spC (.spT (.lf 10281560 10281560) (.lf 11330710 11952883)) (.spT (.lf 10266508 10266508) (.lf 11319655 11941828))) (.lf 16678719 17617944)) (.spT (.spC (.spT (.lf 10251521 10251521) (.lf 11308514 11930987)) (.spT (.lf 10236598 10236598) (.lf 11297482 11914438))) (.lf 16700625 17584951))) (.spC (.spT (.lf 22638023 22638023) (.lf 24656367 26073167)) (.spT (.lf 22619248 22619248) (.lf 24632336 26049135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221740 10221740) (.lf 11280873 11900331)) (.spT (.lf 10206946 10206946) (.lf 11269856 11883807))) (.lf 16621576 17551491)) (.spT (.spC (.spT (.lf 10192216 10192216) (.lf 11253364 11867612)) (.spT (.lf 10177549 10177549) (.lf 11236871 11851119))) (.lf 16589144 17518740))) (.spC (.spT (.lf 22600712 22600712) (.lf 24632289 26039017)) (.spT (.lf 22582413 22582413) (.lf 24608304 26015032)))) (.spT (.spC (.spT (.spC (.spT (.lf 10162944 10162944) (.lf 11225919 11839768)) (.spT (.lf 10148402 10148402) (.lf 11214946 11823308))) (.lf 16611059 17490844)) (.spT (.spC (.spT (.lf 10133922 10133922) (.lf 11203972 11812653)) (.spT (.lf 10119504 10119504) (.lf 11182068 11790749))) (.lf 16578584 17458156))) (.spC (.spT (.lf 22564347 22564347) (.lf 24599609 26008374)) (.spT (.lf 22546511 22546511) (.lf 24587604 25984362)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10105147 10105147) (.lf 11171035 11778045)) (.spT (.lf 10090850 10090850) (.lf 11160147 11767157))) (.lf 16507399 17428256)) (.spT (.spC (.spT (.lf 10076615 10076615) (.lf 11149302 11756606)) (.spT (.lf 10062439 10062439) (.lf 11133002 11740306))) (.spC (.lf 16529300 17503859) (.lf 16513159 17423150)))) (.spC (.spT (.lf 22528902 22528902) (.lf 24578609 25974667)) (.spT (.lf 22511518 22511518) (.lf 24554583 25950641)))) (.spT (.spC (.spT (.spC (.spT (.lf 10048323 10048323) (.lf 11122119 11723531)) (.spT (.lf 10034266 10034266) (.lf 11111268 11712680))) (.spC (.lf 16505088 17473216) (.lf 16488969 17400684))) (.spT (.spC (.spT (.lf 10020268 10020268) (.lf 11095032 11695356)) (.spT (.lf 10006329 10006329) (.lf 11084197 11679103))) (.spC (.lf 16480969 17442056) (.lf 16464874 17369630)))) (.spC (.spT (.lf 22494356 22494356) (.lf 24542641 25938066)) (.spT (.lf 22477412 22477412) (.lf 24530651 25926077))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9992448 9992448) (.lf 11067989 11667768)) (.spT (.lf 9978624 9978624) (.lf 11051768 11651548))) (.spC (.lf 16448831 17414077) (.lf 16448831 17349824))) (.spT (.spC (.spT (.lf 9964859 9964859) (.lf 11046385 11640986)) (.spT (.lf 9951150 9951150) (.lf 11035587 11630188))) (.spC (.lf 16440787 17341559) (.lf 16424748 17325520)))) (.spC (.spT (.lf 22460684 22460684) (.lf 24518708 25904330)) (.spT (.lf 22444169 22444169) (.lf 24506736 25892358)))) (.spT (.spC (.spT (.spC (.spT (.lf 9937499 9937499) (.lf 11024831 11612325)) (.spT (.lf 9923904 9923904) (.lf 11003277 11601548))) (.spC (.spT (.lf 15490575 15490575) (.lf 16424716 17323172)) (.spT (.lf 15479422 15479422) (.lf 16408708 17307164)))) (.spT (.spC (.spT (.lf 9910364 9910364) (.lf 10997899 11585707)) (.spT (.lf 9896881 9896881) (.lf 10981765 11569573))) (.spC (.lf 16360651 17322722) (.spT (.lf 15457279 15457279) (.lf 16392605 17290768))))) (.spC (.spT (.lf 22427865 22427865) (.lf 24494764 25882370)) (.spT (.lf 22411768 22411768) (.lf 24482816 25858473)))))) = true) := by sorry
