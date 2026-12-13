-- Prove2me | Theorems.hex_32.hex_cd.Thm_SymQStab_Half_Certificate_C4_B8_P00_g00
-- name    : SymQStab.Half.Certificate.C4_B8_P00_g00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:11.754561+00:00
-- url     : https://prove2.me/theorems/32cd1371-a67f-5884-a617-f7e80ac2c7ea
-- title:
--   Exact Check 4 witness trees for B8 P00, group 1
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B8_P00.lean#L16-L139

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

theorem SymQStab.Half.Certificate.C4_B8_P00_g00 :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 12979801 27653934) (.spC (.spC (.lf 12433166 26506001) (.spC (.lf 12238898 26020331) (.spC (.lf 12095473 25781290) (.spC (.spT (.lf 14404486 14404486) (.lf 12071757 25721999)) (.spT (.lf 14318570 14318570) (.lf 12024693 25616106)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14234182 14234182) (.lf 11969139 25495697)) (.spT (.lf 14151281 14151281) (.lf 11910867 25367498))) (.spC (.spT (.lf 14069828 14069828) (.lf 11864430 25274670)) (.spT (.lf 13989785 13989785) (.lf 11818175 25164814)))) (.spC (.spC (.spT (.lf 13911117 13911117) (.lf 11772097 25066876)) (.spT (.lf 13833787 13833787) (.lf 11714729 24952138))) (.spC (.spT (.lf 13757763 13757763) (.lf 11669034 24849276)) (.spT (.lf 13683011 13683011) (.lf 11623541 24752603))))) (.spC (.spC (.spC (.spT (.lf 13609500 13609500) (.lf 11579037 24657708)) (.spT (.lf 13537198 13537198) (.lf 11533895 24556138))) (.spC (.spT (.lf 13466078 13466078) (.lf 11488928 24466226)) (.spT (.lf 13396109 13396109) (.lf 11444137 24371045)))) (.spC (.spC (.spT (.lf 13327264 13327264) (.lf 11399343 24275913)) (.spT (.lf 13259516 13259516) (.lf 11360457 24187029))) (.spC (.spT (.lf 13192839 13192839) (.lf 11316204 24098535)) (.spT (.lf 8281974 17490404) (.lf 11277582 24010256)))))))) (.spC (.lf 25034312 53475314) (.spC (.lf 24056409 51323928) (.spC (.lf 23680528 50525180) (.spC (.lf 23495523 50155172) (.lf 23495523 50155172)))))) (.spC (.lf 43097668 92332980) (.spC (.lf 42087566 90312776) (.spC (.lf 41758757 89408551) (.spC (.lf 41595637 89041531) (.lf 41595637 89041531)))))) (.spC (.lf 79078262 170616594) (.spC (.lf 78151564 168454297) (.spC (.lf 77693644 167691098) (.lf 77693644 167691098))))) (.spC (.lf 150414878 329143146) (.spC (.lf 149533541 327086692) (.lf 149533541 327086692)))) (.spC (.lf 290493425 653149105) (.lf 290493425 653149105))) (.spC (.lf 558239978 1316990642) (.lf 558239978 1316990642))) (.lf 1038296214 2614766906)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13369495 28457103) (.lf 16376033 34853990)) (.spT (.lf 13176095 28026246) (.lf 16216733 34487600))) (.spC (.spT (.lf 13074050 27730871) (.lf 16091138 34142184)) (.spT (.lf 12947117 27402800) (.lf 15934913 33814112)))) (.spC (.spC (.spT (.lf 12784572 27065943) (.lf 15810872 33489110)) (.spT (.lf 12623801 26808325) (.lf 15687830 33181506))) (.spC (.spT (.lf 12525558 26431095) (.lf 15565742 32876286)) (.spT (.lf 12428083 26178417) (.lf 15444608 32573450))))) (.spC (.spC (.spC (.spT (.lf 12342840 25936301) (.lf 15338675 32287471)) (.spT (.lf 12127886 25583329) (.lf 15219308 32003974))) (.spC (.spT (.lf 12033503 25366802) (.lf 15100866 31737480)) (.spT (.lf 11951563 25028598) (.lf 14998039 31473068)))) (.spC (.spC (.spT (.lf 11870876 24825716) (.lf 14896785 31226679)) (.spT (.lf 11674454 24608464) (.lf 14795348 30965840))) (.spC (.spT (.lf 11594847 24306480) (.lf 14694459 30735306)) (.spT (.lf 11527107 24115109) (.lf 14608610 30506376)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11447270 23917251) (.lf 14507431 30264252)) (.spT (.lf 11380392 23629764) (.lf 14422675 30052362))) (.spC (.spT (.lf 11201917 23449775) (.lf 14338453 29834867)) (.spT (.lf 11136536 23270849) (.lf 14254766 29618675)))) (.spC (.spC (.spT (.lf 11071233 22988715) (.lf 14171179 29410030)) (.spT (.lf 11006489 22832897) (.lf 14088306 29216661))) (.spC (.spT (.lf 10942154 22677956) (.lf 14005957 29024405)) (.spT (.lf 10888881 22409037) (.lf 13937768 28833477))))) (.spC (.spC (.spC (.spT (.lf 10826484 22258808) (.lf 13857899 28646434)) (.spT (.lf 10666037 22114490) (.lf 13790432 28471017))) (.spC (.spT (.lf 10603621 21856221) (.lf 13709733 28282659)) (.spT (.lf 10551947 21713829) (.lf 13642921 28108948)))) (.spC (.spC (.spT (.lf 10394282 21585151) (.lf 13576206 27948998)) (.spT (.lf 10343628 21444146) (.lf 13510045 27776979))) (.spC (.spT (.lf 10293367 21317288) (.lf 13444398 27619350)) (.spT (.lf 10253237 20975363) (.lf 13391983 27462105))))))) = true) := by sorry
