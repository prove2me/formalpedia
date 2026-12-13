-- Prove2me | Theorems.hex_35.hex_df.Thm_SymQStab_Half_Certificate_C4_B1b_P01_g05
-- name    : SymQStab.Half.Certificate.C4_B1b_P01_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:35.936239+00:00
-- url     : https://prove2.me/theorems/35df3a27-3f2b-5634-a0fe-4242e4857288
-- title:
--   Exact Check 4 witness trees for B1b P01, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1b_P01.lean#L781-L909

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

theorem SymQStab.Half.Certificate.C4_B1b_P01_g05 :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10047081 10047081) (.lf 10755671 11765170)) (.spT (.lf 10030821 10030821) (.lf 10745188 11744204))) (.lf 16169098 16169098)) (.spT (.spC (.spT (.lf 10014631 10014631) (.lf 10724181 11733603)) (.spT (.lf 9998513 9998513) (.lf 10713718 11712678))) (.lf 16140913 16140913))) (.spC (.spT (.lf 21073223 21073223) (.lf 22422378 24581139)) (.spT (.lf 21048392 21048392) (.lf 22389484 24559210)))) (.spT (.spC (.spT (.spC (.spT (.lf 9982464 9982464) (.lf 10693526 11697938)) (.spT (.lf 9966485 9966485) (.lf 10683083 11682274))) (.lf 16113000 16113000)) (.spT (.spC (.spT (.lf 9950575 9950575) (.lf 10667495 11662119)) (.spT (.lf 9934733 9934733) (.lf 10651876 11646500))) (.lf 16085356 16085356))) (.spC (.spT (.lf 21023827 21023827) (.lf 22378653 24529904)) (.spT (.lf 20999525 20999525) (.lf 22356778 24508028))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9918960 9918960) (.lf 10641454 11634444)) (.spT (.lf 9903254 9903254) (.lf 10620670 11613660))) (.lf 16057978 16057978)) (.spT (.spC (.spT (.lf 9887616 9887616) (.lf 10610318 11603742)) (.spT (.lf 9872045 9872045) (.lf 10594761 11582998))) (.lf 16030861 16030861))) (.spC (.spT (.lf 20975481 20975481) (.lf 22334945 24482500)) (.spT (.lf 20951693 20951693) (.lf 22313134 24460688)))) (.spT (.spC (.spT (.spC (.spT (.lf 9856540 9856540) (.lf 10584437 11569658)) (.spT (.lf 9841101 9841101) (.lf 10568910 11548955))) (.lf 16004004 16004004)) (.spT (.spC (.spT (.lf 9825728 9825728) (.lf 10553420 11536685)) (.spT (.lf 9810419 9810419) (.lf 10543084 11521180))) (.lf 15977401 15977401))) (.spC (.spT (.lf 20928157 20928157) (.lf 22302228 24431424)) (.spT (.lf 20904869 20904869) (.lf 22280470 24420545)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9795176 9795176) (.lf 10524070 11503268)) (.spT (.lf 9779997 9779997) (.lf 10513808 11487874))) (.lf 15951050 15951050)) (.spT (.spC (.spT (.lf 9764882 9764882) (.lf 10498474 11471842)) (.spT (.lf 9749831 9749831) (.lf 10488231 11456479))) (.lf 15924948 15924948))) (.spC (.spT (.lf 20881828 20881828) (.lf 22262092 24379334)) (.spT (.lf 20859028 20859028) (.lf 22240330 24368453)))) (.spT (.spC (.spT (.spC (.spT (.lf 9734842 9734842) (.lf 10467353 11442085)) (.spT (.lf 9719917 9719917) (.lf 10457131 11421641))) (.lf 15899092 15899092)) (.spT (.spC (.spT (.lf 9705053 9705053) (.lf 10446849 11411809)) (.spT (.lf 9690252 9690252) (.lf 10431546 11396506))) (.lf 15873478 15873478))) (.spC (.spT (.lf 20836468 20836468) (.lf 22226056 24340444)) (.spT (.lf 20814144 20814144) (.lf 22204414 24318802))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9675512 9675512) (.lf 10416754 11378615)) (.spT (.lf 9660834 9660834) (.lf 10401488 11363349))) (.lf 15848103 15848103)) (.spT (.spC (.spT (.lf 9646216 9646216) (.lf 10391449 11349177)) (.spT (.lf 9631659 9631659) (.lf 10376212 11333940))) (.lf 15822965 15822965))) (.spC (.spT (.lf 20792053 20792053) (.lf 22178460 24298240)) (.spT (.lf 20770193 20770193) (.lf 22156738 24276518)))) (.spT (.spC (.spT (.spC (.spT (.lf 9617162 9617162) (.lf 10366542 11321766)) (.spT (.lf 9602724 9602724) (.lf 10351364 11306588))) (.lf 15798060 15798060)) (.spT (.spC (.spT (.lf 9588346 9588346) (.lf 10336294 11291953)) (.spT (.lf 9574026 9574026) (.lf 10326195 11276805))) (.lf 15773385 15773385))) (.spC (.spT (.lf 20748559 20748559) (.lf 22146036 24256137)) (.spT (.lf 20727150 20727150) (.lf 22124366 24234468)))))) = true) := by sorry
