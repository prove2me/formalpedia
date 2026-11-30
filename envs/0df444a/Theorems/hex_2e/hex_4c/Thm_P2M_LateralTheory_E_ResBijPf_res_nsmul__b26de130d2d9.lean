-- Prove2me | Theorems.hex_2e.hex_4c.Thm_P2M_LateralTheory_E_ResBijPf_res_nsmul__b26de130d2d9
-- name    : P2M_LateralTheory_E_ResBijPf_res_nsmul__b26de130d2d9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:52.823718+00:00
-- url     : https://prove2.me/theorems/2e4c2bcc-fc66-5e43-bbd2-89a7f6aad258
-- title:
--   P2 M Lateral Theory E Res Bij Pf res nsmul  b26de130d2d9: P2 M Lateral Theory E Res Bij Pf res nsmul  b26de130d2d9
-- statement:
--   The P2 M Lateral Theory E Res Bij Pf res nsmul  b26de130d2d9 construction uses the P2 M Lateral Theory E Res Bij Pf res nsmul  b26de130d2d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L16-L17

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf

theorem P2M_LateralTheory_E_ResBijPf_res_nsmul__b26de130d2d9 {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (n : ℕ) (x : Sec F U) :
    Sec.res g (n • x) = n • Sec.res g x := by sorry

alias «LateralTheory».«E».«ResBijPf».«res_nsmul'» := P2M_LateralTheory_E_ResBijPf_res_nsmul__b26de130d2d9
