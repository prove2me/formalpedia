-- Prove2me | Theorems.hex_20.hex_a8.Thm_SymQStab_Half_Certificate_C4_B3_P00_g00
-- name    : SymQStab.Half.Certificate.C4_B3_P00_g00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:35.596629+00:00
-- url     : https://prove2.me/theorems/20a83789-9d67-54e5-886b-de5ad9a12691
-- title:
--   Exact Check 4 witness trees for B3 P00, group 1
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B3_P00.lean#L16-L174

import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

theorem SymQStab.Half.Certificate.C4_B3_P00_g00 :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 15912431 21319744) (.spC (.spC (.lf 15242291 20448562) (.spC (.lf 14944590 20031781) (.spC (.lf 14827835 19856649) (.spC (.spT (.lf 13001797 13001797) (.lf 14798761 19827519)) (.spT (.lf 12924248 12924248) (.lf 14741066 19740976)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12848078 12848078) (.lf 14673095 19647475)) (.spT (.lf 12773249 12773249) (.lf 14615946 19561751))) (.spC (.spT (.lf 12699728 12699728) (.lf 14544732 19476360)) (.spT (.lf 12627480 12627480) (.lf 14488027 19398392)))) (.spC (.spC (.spT (.lf 12556472 12556472) (.lf 14430655 19319976)) (.spT (.lf 12486673 12486673) (.lf 14360331 19235586))) (.spC (.spT (.lf 12418051 12418051) (.lf 14304617 19151961)) (.spT (.lf 12350579 12350579) (.lf 14262750 19082182))))) (.spC (.spC (.spC (.spT (.lf 12284226 12284226) (.lf 14194475 19006846)) (.spT (.lf 12218965 12218965) (.lf 14139136 18930754))) (.spC (.spT (.lf 12154770 12154770) (.lf 14083985 18861742)) (.spT (.lf 12091614 12091614) (.lf 14029024 18779299)))) (.spC (.spC (.spT (.lf 12029473 12029473) (.lf 13974805 18711499)) (.spT (.lf 11968323 11968323) (.lf 13933903 18643330))) (.spC (.spT (.lf 11908139 11908139) (.lf 13879579 18582216)) (.spT (.lf 11848899 11848899) (.lf 13825468 18501048)))))))) (.spC (.lf 30661666 41274644) (.spC (.lf 29463945 39597834) (.spC (.lf 29003571 39022367) (.spC (.lf 28776980 38682481) (.lf 28776980 38682481)))))) (.spC (.lf 52675118 71383867) (.spC (.lf 51440545 69737770) (.spC (.lf 51038666 69134951) (.spC (.lf 50839296 68835896) (.lf 50839296 68835896)))))) (.spC (.lf 96320965 132343893) (.spC (.lf 95192204 130838878) (.spC (.lf 94634437 130095189) (.lf 94634437 130095189))))) (.spC (.lf 182088431 257266462) (.spC (.lf 181021507 255843896) (.lf 181021507 255843896)))) (.spC (.lf 347526451 519208680) (.lf 347526451 519208680))) (.spC (.lf 656894151 1093315375) (.lf 656894151 1093315375))) (.lf 1200517074 2432110202)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16371953 21914634) (.lf 23735415 31863141)) (.spT (.lf 18942945 18942945) (.lf 19858609 26615783))) (.spC (.spT (.lf 18724672 18724672) (.lf 19666547 26346294)) (.spT (.lf 18513367 18513367) (.lf 19513500 26116723)))) (.spC (.spC (.spT (.lf 18308703 18308703) (.lf 19340686 25869430)) (.spT (.lf 18110371 18110371) (.lf 19171196 25643444))) (.spC (.spT (.lf 15307696 20423180) (.lf 19023156 25401897)) (.spT (.lf 15173679 20263213) (.lf 18856611 25198342))))) (.spC (.spC (.spC (.spT (.lf 15060501 20011714) (.lf 18715963 24983142)) (.spT (.lf 14885238 19845136) (.lf 18588395 24782679))) (.spC (.spT (.lf 14697798 19541215) (.lf 18444296 24584578)) (.spT (.lf 14583419 19383102) (.lf 18300761 24387216)))) (.spC (.spC (.spT (.lf 14483208 19219995) (.lf 18175006 24189723)) (.spT (.lf 14229719 19082004) (.lf 18033704 24013095))) (.spC (.spT (.lf 14132539 18799984) (.lf 17910545 23837325)) (.spT (.lf 14036306 18660058) (.lf 17788586 23663098)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13951707 18520111) (.lf 17681371 23492997)) (.spT (.lf 13856705 18381976) (.lf 17560973 23320999))) (.spC (.spT (.lf 13762650 18262236) (.lf 17441774 23167735)) (.spT (.lf 13614433 18061691) (.lf 17339776 23006237)))) (.spC (.spC (.spT (.spC (.lf 13467377 17880489) (.lf 13467377 17880489)) (.lf 17238243 22863418)) (.spT (.spC (.lf 13382141 17752568) (.lf 13382141 17752568)) (.lf 17129140 22703960))) (.spC (.spT (.spC (.lf 13310513 17637391) (.lf 13271518 17559399)) (.lf 17037457 22562281)) (.spT (.spC (.spT (.lf 13212735 13212735) (.lf 13219903 17494780)) (.spT (.lf 13152547 13152547) (.lf 13168212 17417244))) (.lf 16938017 22429693))))) (.spC (.spC (.spC (.spT (.spC (.lf 13025363 17283648) (.spT (.lf 13034301 13034301) (.lf 13076243 17283648))) (.lf 16840873 22283282)) (.spT (.spC (.spT (.lf 12976217 12976217) (.lf 13025140 17206963)) (.spT (.lf 12918811 12918811) (.lf 12974557 17143734))) (.lf 16742485 22152097))) (.spC (.spT (.spC (.spT (.lf 12862070 12862070) (.lf 12930419 17086804)) (.spT (.lf 12805983 12805983) (.lf 12886417 17017657))) (.lf 16644971 22021993)) (.spT (.spC (.spT (.lf 12750538 12750538) (.lf 12839414 16955858)) (.spT (.lf 12695725 12695725) (.lf 12788865 16898990))) (.lf 16563855 21892208)))) (.spC (.spC (.spT (.spC (.spT (.lf 12641532 12641532) (.lf 12744923 16829305)) (.spT (.lf 12587950 12587950) (.lf 12694648 16753892))) (.lf 16474385 21770414)) (.spT (.spC (.spT (.lf 12534967 12534967) (.lf 12662021 16703893)) (.spT (.lf 12482575 12482575) (.lf 12625248 16642606))) (.lf 16394061 21649929))) (.spC (.spT (.spC (.spT (.lf 12430762 12430762) (.lf 12569828 16578228)) (.spT (.lf 12379520 12379520) (.lf 12533253 16529460))) (.lf 16306267 21522159)) (.spT (.spC (.spT (.lf 12328839 12328839) (.lf 12496499 16466889)) (.spT (.lf 12278710 12278710) (.lf 12447969 16418359))) (.lf 16226879 21411016))))))) = true) := by sorry
