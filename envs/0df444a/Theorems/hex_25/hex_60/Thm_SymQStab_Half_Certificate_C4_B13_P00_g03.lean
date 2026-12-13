-- Prove2me | Theorems.hex_25.hex_60.Thm_SymQStab_Half_Certificate_C4_B13_P00_g03
-- name    : SymQStab.Half.Certificate.C4_B13_P00_g03
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:36.685664+00:00
-- url     : https://prove2.me/theorems/2560df4a-7f5d-514f-bacd-54a18ed72ee7
-- title:
--   Exact Check 4 witness trees for B13 P00, group 4
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B13_P00.lean#L431-L534

import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

theorem SymQStab.Half.Certificate.C4_B13_P00_g03 :
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12490371 28614357) (.lf 15522015 35526505)) (.spT (.lf 12417470 28352716) (.lf 15431419 35224520))) (.spC (.spT (.lf 12320269 27984319) (.lf 15310625 34921946)) (.spT (.lf 12248220 27741360) (.lf 15221089 34638416)))) (.spC (.spC (.spT (.lf 12059508 27501329) (.lf 15133500 34358696)) (.spT (.lf 12000738 27033938) (.lf 15059750 34093196))) (.spC (.spT (.lf 11918780 26817737) (.lf 14956901 33828784)) (.spT (.lf 11860809 26589946) (.lf 14884153 33566893))))) (.spC (.spC (.spC (.spT (.lf 11804382 26380593) (.lf 14813342 33324347)) (.spT (.lf 11735418 26175954) (.lf 14726799 33079141))) (.spC (.spT (.lf 11563701 25865350) (.lf 14654988 32849368)) (.spT (.lf 11393468 25549967) (.lf 14583639 32613918)))) (.spC (.spC (.spT (.lf 11338047 25364068) (.lf 14512700 32393657)) (.spT (.lf 11282847 25186325) (.lf 14442044 32181690))) (.spC (.spT (.lf 11227840 25009121) (.lf 14371636 31970382)) (.spT (.lf 11184067 24714308) (.lf 14315606 31760271)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11135009 24542833) (.lf 14252811 31557889)) (.spT (.lf 11080745 24382537) (.lf 14183353 31363406))) (.spC (.spT (.lf 10927148 24119408) (.lf 14128030 31183423)) (.spT (.lf 10884547 23954168) (.lf 14072950 30990643)))) (.spC (.spC (.spT (.lf 10842294 23803902) (.lf 14018320 30813062)) (.spT (.lf 10800024 23653608) (.lf 13963668 30635442))) (.spC (.spT (.lf 10659764 23402335) (.lf 13922957 30472587)) (.spT (.lf 10607816 23260379) (.lf 13855107 30296175))))) (.spC (.spC (.spC (.spT (.lf 10566372 23125548) (.lf 13800976 30133856)) (.spT (.lf 10535446 22890448) (.lf 13760583 29985748))) (.spC (.spT (.lf 10494492 22757504) (.lf 13707092 29825223)) (.spT (.lf 10463777 22631089) (.lf 13666973 29678122)))) (.spC (.spC (.spT (.lf 10316624 22392354) (.lf 13613689 29518270)) (.spT (.lf 10286458 22267235) (.lf 13573883 29372314))) (.spC (.spT (.lf 10256293 22142322) (.lf 13534077 29226565)) (.spT (.lf 10226304 22031125) (.lf 13494504 29094654))))))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10188904 21922795) (.lf 13445151 28960492)) (.spT (.lf 10159083 21799104) (.lf 13405800 28816202))) (.spC (.spT (.lf 10025008 21597738) (.lf 13366678 28698785)) (.spT (.lf 9995667 21501155) (.lf 13327556 28581419)))) (.spC (.spC (.spT (.lf 9966723 21380131) (.lf 13288964 28439893)) (.spT (.lf 9937552 21167629) (.lf 13250070 28310245))) (.spC (.spT (.spC (.lf 9918105 21065100) (.lf 9918105 21065100)) (.lf 13224140 28193738)) (.spT (.spC (.lf 9889105 20976387) (.spT (.lf 8187868 17401214) (.lf 9840818 20937758))) (.lf 13185473 28084181))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8125121 17284185) (.lf 9811467 20886833)) (.spT (.lf 8117140 17258546) (.lf 9801829 20819367))) (.lf 13159060 27986814)) (.spT (.spC (.spT (.lf 8101363 17206217) (.lf 9782778 20760117)) (.spT (.lf 8085447 17155541) (.lf 9763559 20702459))) (.lf 13120583 27858558))) (.spC (.spT (.spC (.spT (.lf 8069678 17074434) (.lf 9744517 20652499)) (.spT (.lf 8053793 17023931) (.lf 9725335 20594953))) (.lf 13094994 27756278)) (.spT (.spC (.spT (.lf 8030244 16978696) (.lf 9696898 20539276)) (.spT (.lf 8014405 16928341) (.lf 9677772 20481898))) (.lf 13056705 27641409)))) (.spC (.spC (.spT (.spC (.spT (.lf 7998570 16845243) (.lf 9658650 20429508)) (.spT (.lf 7953142 16792663) (.lf 9649309 20373461))) (.lf 13025007 27533876)) (.spT (.spC (.spT (.lf 7933734 16738764) (.lf 9625763 20310824)) (.spT (.lf 7926054 16695630) (.lf 9616445 20264233))) (.lf 12993224 27425812))) (.spC (.spT (.spC (.spT (.lf 7901812 16650048) (.lf 9587032 20207736)) (.spT (.lf 7886318 16600630) (.lf 9568234 20151341))) (.lf 12967920 27337163)) (.spT (.spC (.spT (.lf 7870930 16522659) (.lf 9549564 20103746)) (.spT (.lf 7822084 16476342) (.lf 9535493 20052152))) (.lf 12942617 27235950)))))) = true) := by sorry
