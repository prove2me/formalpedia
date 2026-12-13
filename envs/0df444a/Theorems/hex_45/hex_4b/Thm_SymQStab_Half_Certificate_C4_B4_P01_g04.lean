-- Prove2me | Theorems.hex_45.hex_4b.Thm_SymQStab_Half_Certificate_C4_B4_P01_g04
-- name    : SymQStab.Half.Certificate.C4_B4_P01_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:19.229955+00:00
-- url     : https://prove2.me/theorems/454ba517-6fe0-5ac7-8912-08e4f0fdcd46
-- title:
--   Exact Check 4 witness trees for B4 P01, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B4_P01.lean#L606-L734

import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

theorem SymQStab.Half.Certificate.C4_B4_P01_g04 :
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13825527 17383696) (.lf 16310299 20505589)) (.spT (.lf 13771731 17316513) (.lf 16246835 20426259))) (.lf 26193876 32927087)) (.spT (.spC (.spT (.lf 13731384 17257538) (.lf 16199236 20358173)) (.spT (.lf 13691195 17195494) (.lf 16151824 20287055))) (.lf 26091656 32861178))) (.spC (.spT (.spC (.spT (.lf 13625009 17102495) (.lf 16110865 20217682)) (.spT (.lf 13553795 17017418) (.lf 16063757 20154871))) (.lf 26031453 32713375)) (.spT (.spC (.spT (.lf 13505916 16967045) (.lf 16007011 20093414)) (.spT (.lf 13473007 16904457) (.lf 15968008 20023208))) (.lf 25970930 32647801)))) (.spC (.spC (.spT (.spC (.spT (.lf 13433744 16847021) (.lf 15921474 19956684)) (.spT (.lf 13394406 16731953) (.lf 15874852 19894521))) (.lf 25951578 32501118)) (.spT (.spC (.spT (.lf 13358254 16681339) (.lf 15832004 19835371)) (.spT (.lf 13325736 16627353) (.lf 15793465 19773708))) (.lf 25875623 32451994))) (.spC (.spT (.spC (.spT (.lf 13231675 16578721) (.lf 15754925 19717397)) (.spT (.lf 13186538 16520327) (.lf 15701180 19648297))) (.lf 25774742 32315543)) (.spT (.spC (.spT (.lf 13097779 16411466) (.lf 15668371 19594104)) (.spT (.lf 13059482 16359687) (.lf 15622557 19533018))) (.lf 25699377 32195939))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13025348 16307761) (.lf 15581724 19472799)) (.spT (.lf 12987299 16263904) (.lf 15536208 19419697))) (.lf 25679018 32130872)) (.spT (.spC (.spT (.lf 12955610 16212362) (.lf 15498300 19360454)) (.spT (.lf 12923996 16167097) (.lf 15460481 19307507))) (.lf 25603859 32011734))) (.spC (.spT (.spC (.spT (.lf 12886268 16113792) (.lf 15415348 19245035)) (.spT (.lf 12861074 16074708) (.lf 15385211 19199829))) (.lf 25544136 31927002)) (.spT (.spC (.spT (.lf 12823644 16027638) (.lf 15340434 19143663)) (.spT (.lf 12798622 15973853) (.lf 15310501 19083798))) (.lf 25509230 31848417)))) (.spC (.spC (.spT (.spC (.spT (.lf 12650178 15815560) (.lf 15275687 19037775)) (.spT (.lf 12613153 15765378) (.lf 15230977 18978162))) (.lf 25454510 31769998)) (.spT (.spC (.spT (.lf 12580306 15722939) (.lf 15191313 18927356)) (.spT (.lf 12555759 15684729) (.lf 15161672 18882894))) (.lf 25399822 31671884))) (.spC (.spT (.spC (.spT (.lf 12522977 15639803) (.lf 15122085 18829618)) (.spT (.lf 12498565 15594435) (.lf 15092607 18778032))) (.lf 25365062 31593830)) (.spT (.spC (.spT (.lf 12468069 15549386) (.lf 15055782 18725214)) (.spT (.lf 12437644 15505700) (.lf 15019042 18673779))) (.lf 25290823 31496155)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12410584 15409028) (.lf 14986365 18628755)) (.spT (.lf 12380402 15373123) (.lf 14949920 18585020))) (.lf 25259836 31470287)) (.spT (.spC (.spT (.lf 12350221 15329582) (.lf 14913474 18533649)) (.spT (.lf 12326123 15292185) (.lf 14884375 18490000))) (.lf 25210549 31379223))) (.spC (.spT (.spC (.spT (.lf 12244032 15195491) (.lf 14855318 18445092)) (.spT (.lf 12220117 15158316) (.lf 14826304 18401570))) (.lf 25175855 31282084)) (.spT (.spC (.spT (.lf 12196308 15119059) (.lf 14797417 18355994)) (.spT (.lf 12160542 15077925) (.lf 14754022 18305368))) (.lf 25102241 31253507)))) (.spC (.spC (.spT (.spC (.spT (.lf 12136790 15042807) (.lf 14725205 18263946)) (.spT (.lf 12101128 14994582) (.lf 14681938 18206256))) (.lf 25106402 31146887)) (.spT (.spC (.spT (.lf 12084760 14964353) (.lf 14662078 18171682)) (.spT (.lf 12003995 14877659) (.lf 14633441 18135886))) (.lf 25057414 31134223))) (.spC (.spT (.spC (.spT (.lf 12035163 14840984) (.lf 14601903 18092189)) (.spT (.lf 11954752 14797468) (.lf 14573412 18042329))) (.lf 24996358 31050653)) (.spT (.spC (.spT (.lf 11931437 14763702) (.lf 14544990 18002235)) (.spT (.lf 11857218 14725815) (.lf 14523673 17959602))) (.lf 25012620 30996131))))) = true) := by sorry
