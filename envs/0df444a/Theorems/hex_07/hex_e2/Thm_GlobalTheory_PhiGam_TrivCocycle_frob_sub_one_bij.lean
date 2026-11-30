-- Prove2me | Theorems.hex_07.hex_e2.Thm_GlobalTheory_PhiGam_TrivCocycle_frob_sub_one_bij
-- name    : GlobalTheory.PhiGam.TrivCocycle.frob_sub_one_bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:14:34.093411+00:00
-- url     : https://prove2.me/theorems/07e27eef-5c13-4cf0-b135-f23fbf5f8542
-- title:
--   Triv Cocycle: frob sub one bij
-- statement:
--   The Triv Cocycle construction uses the frob sub one bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSubOneBij.lean#L9-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobSubOneBij.lean#L9-L61

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_18.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubIdBijOfContracting
import Definitions.hex_f2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobSubOneBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.TrivCocycle
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.PhiGam.TrivCocycle.frob_sub_one_bij {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] (R : RingPG k l) {n : ℕ} [NeZero n] :
    (∀ s : ZMod n → k⟦X⟧, ∃ m : ZMod n → k⟦X⟧,
      ∀ i, R.φ (vv k * (m (i - 1) : k⸨X⸩)) - vv k * (m i : k⸨X⸩) = vv k * (s i : k⸨X⸩)) ∧
    ∀ m : ZMod n → k⟦X⟧, (∀ i, R.φ (vv k * (m (i - 1) : k⸨X⸩)) = vv k * (m i : k⸨X⸩)) → m = 0 := by sorry
