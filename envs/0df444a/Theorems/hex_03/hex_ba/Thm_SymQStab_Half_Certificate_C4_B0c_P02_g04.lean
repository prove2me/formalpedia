-- Prove2me | Theorems.hex_03.hex_ba.Thm_SymQStab_Half_Certificate_C4_B0c_P02_g04
-- name    : SymQStab.Half.Certificate.C4_B0c_P02_g04
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:57.724482+00:00
-- url     : https://prove2.me/theorems/03ba52b0-3797-5604-bbf7-85745587188b
-- title:
--   Exact Check 4 witness trees for B0c P02, group 5
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0c_P02.lean#L811-L889

import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

theorem SymQStab.Half.Certificate.C4_B0c_P02_g04 :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33317716 33317716) (.lf 37365216 38683182)) (.spT (.lf 33266182 33266182) (.lf 37310535 38628501))) (.spC (.spT (.lf 33216189 33216189) (.lf 37274117 38573891)) (.spT (.lf 33167687 33167687) (.lf 42606110 42606110)))) (.spC (.spC (.spT (.lf 33120631 33120631) (.lf 42572912 42572912)) (.spT (.lf 33074976 33074976) (.lf 42541053 42541053))) (.spC (.spT (.lf 33030680 33030680) (.lf 42510492 42510492)) (.spT (.lf 32987701 32987701) (.lf 42481189 42481189))))) (.spC (.spC (.spC (.spT (.lf 32946000 32946000) (.lf 42453105 42453105)) (.spT (.lf 32905540 32905540) (.lf 42426204 42426204))) (.spC (.spT (.lf 32866283 32866283) (.lf 42400449 42400449)) (.spT (.lf 32828196 32828196) (.lf 42375806 42375806)))) (.spC (.spC (.spT (.lf 32791243 32791243) (.lf 42352243 42352243)) (.spT (.lf 32755394 32755394) (.lf 42329727 42329727))) (.spC (.spT (.lf 32720616 32720616) (.lf 42308229 42308229)) (.spT (.lf 32686879 32686879) (.lf 42287719 42287719)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32654155 32654155) (.lf 42268168 42268168)) (.spT (.lf 32622415 32622415) (.lf 42249550 42249550))) (.spC (.spT (.lf 32591632 32591632) (.lf 42231837 42231837)) (.spT (.lf 32561782 32561782) (.lf 42215006 42215006)))) (.spC (.spC (.spT (.lf 32532837 32532837) (.lf 42199030 42199030)) (.spT (.lf 32504774 32504774) (.lf 42183887 42183887))) (.spC (.spT (.lf 32477570 32477570) (.lf 42169555 42169555)) (.spT (.lf 32451203 32451203) (.lf 42156010 42156010))))) (.spC (.spC (.spC (.spT (.lf 32425649 32425649) (.lf 42143231 42143231)) (.spT (.lf 32400888 32400888) (.lf 42131199 42131199))) (.spC (.spT (.lf 32376901 32376901) (.lf 42119893 42119893)) (.spT (.lf 32353666 32353666) (.lf 42109295 42109295)))) (.spC (.spC (.spT (.lf 32331165 32331165) (.lf 42099385 42099385)) (.spT (.lf 32309380 32309380) (.lf 42090146 42090146))) (.spC (.spT (.lf 32288292 32288292) (.lf 42081560 42081560)) (.spT (.lf 32267884 32267884) (.lf 42073612 42073612))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 58441367 58441367) (.lf 65868581 68838228)) (.spT (.lf 58241386 58241386) (.lf 65740056 68677573))) (.spC (.spT (.lf 58060068 58060068) (.lf 76021570 76021570)) (.spT (.lf 57895736 57895736) (.lf 75922103 75922103)))) (.spC (.spC (.spT (.lf 56548891 58943678) (.lf 75837357 75837357)) (.spT (.lf 56338674 58702327) (.lf 75766034 75766034))) (.spC (.spT (.lf 56283629 58615961) (.lf 75706976 75706976)) (.spT (.lf 56201262 58534340) (.lf 75659151 75659151))))) (.spC (.spC (.spC (.spT (.spC (.lf 56174127 58476096) (.lf 56174127 58476096)) (.lf 75621630 75621630)) (.spT (.spC (.lf 56119296 58390004) (.lf 56119296 58390004)) (.lf 75593580 75593580))) (.spC (.spT (.spC (.lf 56091921 58362908) (.lf 56091921 58362908)) (.lf 75574250 75574250)) (.spT (.spC (.lf 55937703 58177227) (.lf 55937703 58177227)) (.lf 75562962 75562962)))) (.spC (.spC (.spT (.spC (.lf 55910416 58150187) (.lf 55910416 58150187)) (.lf 75559101 75559101)) (.spT (.spC (.lf 55756411 57996429) (.lf 55756411 57996429)) (.lf 75562111 75562111))) (.spC (.spT (.spC (.lf 55756411 57964749) (.lf 55756411 57964749)) (.lf 75571485 75571485)) (.spT (.spC (.lf 55729186 57937772) (.lf 55729186 57937772)) (.lf 75586761 75586761)))))) = true) := by sorry
