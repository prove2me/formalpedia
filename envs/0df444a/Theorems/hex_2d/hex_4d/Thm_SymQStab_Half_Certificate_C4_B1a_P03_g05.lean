-- Prove2me | Theorems.hex_2d.hex_4d.Thm_SymQStab_Half_Certificate_C4_B1a_P03_g05
-- name    : SymQStab.Half.Certificate.C4_B1a_P03_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:47.714248+00:00
-- url     : https://prove2.me/theorems/2d4d3fd8-00bc-5d35-ab76-0c5b5c480b16
-- title:
--   Exact Check 4 witness trees for B1a P03, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B1a_P03.lean#L801-L879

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

theorem SymQStab.Half.Certificate.C4_B1a_P03_g05 :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61147182 65295371) (.lf 61147182 65295371)) (.lf 84677084 84677084)) (.spT (.spC (.lf 61236841 65348866) (.lf 61236841 65348866)) (.lf 84807344 84807344))) (.spC (.spT (.spC (.spT (.lf 58082020 58082020) (.lf 61356590 65467385)) (.spT (.lf 58097843 58097843) (.lf 61386535 65467385))) (.lf 84941427 84941427)) (.spT (.spC (.spT (.lf 58114746 58114746) (.lf 61416523 65491066)) (.spT (.lf 58132695 58132695) (.lf 61446512 65521055))) (.lf 85079065 85079065)))) (.spC (.spC (.spT (.spC (.spT (.lf 58151655 58151655) (.lf 61476487 65544877)) (.spT (.lf 58171596 58171596) (.lf 61536552 65574909))) (.lf 85220010 85220010)) (.spT (.spC (.spT (.lf 58192488 58192488) (.lf 61566628 65603750)) (.spT (.lf 58214299 58214299) (.lf 61596705 65633827))) (.lf 85364038 85364038))) (.spC (.spT (.spC (.spT (.lf 58237004 58237004) (.lf 61656858 65657138)) (.spT (.lf 58260574 58260574) (.lf 61656858 65687273))) (.lf 85510938 85510938)) (.spT (.spC (.spT (.lf 58284983 58284983) (.lf 61717040 65716081)) (.spT (.lf 58310207 58310207) (.lf 61747220 65746261))) (.lf 85660520 85660520))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58336221 58336221) (.lf 61807057 65768876)) (.spT (.lf 58363002 58363002) (.lf 61837296 65799114))) (.lf 85812606 85812606)) (.spT (.spC (.spT (.lf 58390527 58390527) (.lf 61897639 65858214)) (.spT (.lf 58418776 58418776) (.lf 61927922 65888497))) (.lf 85967033 85967033))) (.spC (.spT (.spC (.spT (.lf 58447727 58447727) (.lf 61946958 65900641)) (.spT (.lf 58477360 58477360) (.lf 61977161 65961047))) (.lf 86123651 86123651)) (.spT (.spC (.spT (.lf 58507655 58507655) (.lf 62037745 65990225)) (.spT (.lf 58538596 58538596) (.lf 62067992 66020472))) (.lf 86282320 86282320)))) (.spC (.spC (.spT (.spC (.spT (.lf 58570162 58570162) (.lf 62128518 66074162)) (.spT (.lf 58602338 58602338) (.lf 62189131 66104469))) (.lf 86442911 86442911)) (.spT (.spC (.spT (.lf 58635106 58635106) (.lf 62219616 66103394)) (.spT (.lf 58668450 58668450) (.lf 62249967 66164096))) (.lf 86605304 86605304))) (.spC (.spT (.spC (.spT (.lf 58702354 58702354) (.lf 62310773 66218024)) (.spT (.lf 58736804 58736804) (.lf 62341183 66248434))) (.lf 86769388 86769388)) (.spT (.spC (.spT (.lf 58771785 58771785) (.lf 62402123 66277347)) (.spT (.lf 58807282 58807282) (.lf 62463062 66307817))) (.lf 86935061 86935061)))))) = true) := by sorry
