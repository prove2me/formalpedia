-- Prove2me | Theorems.hex_32.hex_ce.Thm_LateralTheory_EWeil_AdicFinPf_lev_smul
-- name    : LateralTheory.EWeil.AdicFinPf.lev_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:27.276202+00:00
-- url     : https://prove2.me/theorems/32ce7c5b-7788-5634-9af3-53fc50dbbf6b
-- title:
--   Adic Fin Pf: lev smul
-- statement:
--   The Adic Fin Pf construction uses the lev smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L17-L18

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

theorem LateralTheory.EWeil.AdicFinPf.lev_smul (k : ℕ) (r : ℤ_[l]) (x : Hl l E n i) :
    LateralTheory.KummerTheory.lev l (r • x) k = PadicInt.toZModPow k r • LateralTheory.KummerTheory.lev l x k := by sorry
