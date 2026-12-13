-- Prove2me | Theorems.hex_0a.hex_65.Thm_SymQStab_Half_Certificate_C4_B9_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B9_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:16.197696+00:00
-- url     : https://prove2.me/theorems/0a6546d8-c8f9-57f5-a09d-c5175e4bcbbf
-- title:
--   Exact Check 4 witness trees for B9 P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B9_P02.lean#L791-L874

import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

theorem SymQStab.Half.Certificate.C4_B9_P02_g05 :
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15641281 19719890) (.lf 18118408 22833991)) (.spT (.lf 15625977 19616774) (.lf 18100679 22798534))) (.lf 28088815 35443017)) (.spT (.spC (.spT (.lf 15546085 19571633) (.lf 18089990 22751514)) (.spT (.lf 15538509 19537920) (.lf 18081174 22716251))) (.lf 28165373 35372191))) (.spC (.spT (.spC (.spT (.lf 15530940 19498273) (.lf 18072367 22675056)) (.spT (.lf 15523364 19464560) (.lf 18063551 22639793))) (.lf 28165387 35304555)) (.spT (.spC (.spT (.lf 15515788 19427969) (.lf 18054735 22601652)) (.spT (.lf 15500643 19395820) (.lf 18037112 22566407))) (.lf 28151641 35233799)))) (.spC (.spC (.spT (.spC (.spT (.lf 15493041 19364652) (.lf 18028266 22533684)) (.spT (.lf 15493041 19329407) (.lf 18028266 22498438))) (.lf 28151587 35165806)) (.spT (.spC (.spT (.lf 15477908 19294353) (.lf 18010656 22460288)) (.spT (.lf 15470339 19251865) (.lf 18001849 22416253))) (.lf 28137841 35095050))) (.spC (.spT (.spC (.spT (.lf 15455209 19216293) (.lf 17984243 22377586)) (.spT (.lf 15384958 19189872) (.lf 17984243 22351164))) (.lf 28137855 35038775)) (.spT (.spC (.spT (.lf 15440072 19160558) (.lf 17966629 22318754)) (.spT (.lf 15369890 19125329) (.lf 17966629 22283525))) (.lf 28137855 34971136))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15354865 19028714) (.lf 17949066 22253936)) (.spT (.lf 15339796 18996650) (.lf 17931452 22218708))) (.lf 28137935 34915162)) (.spT (.spC (.spT (.lf 15338064 18956000) (.lf 17929426 22177694)) (.spT (.lf 15268027 18929710) (.lf 17929426 22151404))) (.lf 28137935 34858823))) (.spC (.spT (.spC (.spT (.lf 15258127 18901442) (.lf 17917800 22121047)) (.spT (.lf 15250702 18868132) (.lf 17909081 22086170))) (.lf 28228121 34892538)) (.spT (.spC (.spT (.lf 15250702 18843676) (.lf 17909081 22061714)) (.spT (.lf 15235852 18794494) (.lf 17891643 22009399))) (.lf 28318306 34926385)))) (.spC (.spC (.spT (.spC (.spT (.lf 15235859 18773149) (.lf 17891652 21988055)) (.spT (.lf 15221010 18741406) (.lf 17874213 21953178))) (.lf 28318320 34870171)) (.spT (.spC (.spT (.lf 15213585 18718363) (.lf 17865494 21928569)) (.spT (.lf 15213585 18692193) (.lf 17865494 21902399))) (.lf 28332147 34816975))) (.spC (.spT (.spC (.spT (.lf 15213588 18655783) (.lf 17865498 21865989)) (.spT (.lf 15198731 18632748) (.lf 17848052 21839819))) (.lf 28332154 34771845)) (.spT (.spC (.spT (.lf 15198731 18602524) (.lf 17848052 21809596)) (.spT (.lf 15198731 18567631) (.lf 17848052 21774702))) (.lf 28332154 34715452)))))) = true) := by sorry
