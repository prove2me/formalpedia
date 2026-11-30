-- Prove2me | Theorems.hex_0c.hex_94.Thm_LateralTheory_EWeil_AdicFinPf_gen_mod
-- name    : LateralTheory.EWeil.AdicFinPf.gen_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:39.876589+00:00
-- url     : https://prove2.me/theorems/0c9493dd-57ac-59bd-b0bd-74429e033f14
-- title:
--   Adic Fin Pf: gen mod
-- statement:
--   The Adic Fin Pf construction uses the gen mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicFinPf.lean#L30-L41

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
open LateralTheory.KummerTheory

theorem LateralTheory.EWeil.AdicFinPf.gen_mod {ι : Type*} (g : ι → Hl l E n i)
    (hg : ∀ x : Hl l E n i, ∃ t y, x = g t + ((l : ℤ_[l]) ^ 1) • y) :
    ∀ (k : ℕ) (x : Hl l E n i), ∃ m ∈ Submodule.span ℤ_[l] (Set.range g), ∃ y, x = m + ((l : ℤ_[l]) ^ k) • y := by sorry
