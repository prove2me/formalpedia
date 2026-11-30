-- Prove2me | Theorems.hex_44.hex_36.Thm_LateralTheory_EWeil_AdicFinPf_red_smul
-- name    : LateralTheory.EWeil.AdicFinPf.red_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:32:23.882584+00:00
-- url     : https://prove2.me/theorems/4436f246-ec67-5bc9-81f6-ebe1833b9a2d
-- title:
--   Adic Fin Pf: red smul
-- statement:
--   The Adic Fin Pf construction uses the red smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L23-L26

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_b2.hex_fe.Def_Development_EtaleCohomology_WeilConjectures_AdicFinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.EtC
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicFinPf
variable (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ)

theorem LateralTheory.EWeil.AdicFinPf.red_smul {Q q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) (c : ZMod Q) (z : Ht Q E n i) :
    red Q q E n i (c • z) = ZMod.castHom h (ZMod q) c • red Q q E n i z := by sorry
