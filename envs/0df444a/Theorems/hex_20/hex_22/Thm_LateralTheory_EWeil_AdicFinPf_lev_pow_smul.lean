-- Prove2me | Theorems.hex_20.hex_22.Thm_LateralTheory_EWeil_AdicFinPf_lev_pow_smul
-- name    : LateralTheory.EWeil.AdicFinPf.lev_pow_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:31.039596+00:00
-- url     : https://prove2.me/theorems/2022910e-c9e8-54dd-a637-fc9f34939085
-- title:
--   Adic Fin Pf: lev pow smul
-- statement:
--   The Adic Fin Pf construction uses the lev pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L43-L44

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

theorem LateralTheory.EWeil.AdicFinPf.lev_pow_smul (k : ℕ) (y : Hl l E n i) : LateralTheory.KummerTheory.lev l (((l : ℤ_[l]) ^ k) • y) k = 0 := by sorry
