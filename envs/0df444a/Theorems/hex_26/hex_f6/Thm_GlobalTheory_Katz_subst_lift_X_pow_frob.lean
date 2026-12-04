-- Prove2me | Theorems.hex_26.hex_f6.Thm_GlobalTheory_Katz_subst_lift_X_pow_frob
-- name    : GlobalTheory.Katz.subst_lift_X_pow_frob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:31.56927+00:00
-- url     : https://prove2.me/theorems/26f6a88f-d5c4-51f6-b112-2e7d4d90e011
-- title:
--   Katz: subst lift X pow frob
-- statement:
--   The Katz construction uses the subst lift X pow frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstLiftXPowFrob.lean#L65-L70

import Mathlib
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.Katz
variable (p : ℕ) [Fact p.Prime] {k k' k'' : Type} [Field k] [CharP k p] [Field k'] [CharP k' p]
  [Field k''] [CharP k'' p]

theorem GlobalTheory.Katz.subst_lift_X_pow_frob [PerfectRing k p] (h : (p : k) = 0) {d : ℕ}
    (f : MvPowerSeries (Fin d) (Fr p k)) :
    subst (fun j => lift p ((X j : MvPowerSeries (Fin d) k) ^ p)) (MvPowerSeries.map (frMap p (frobRing h)) f) =
      KatzF.frobS p f := by sorry
