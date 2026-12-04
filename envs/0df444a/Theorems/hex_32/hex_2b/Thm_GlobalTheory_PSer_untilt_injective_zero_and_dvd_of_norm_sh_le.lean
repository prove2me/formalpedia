-- Prove2me | Theorems.hex_32.hex_2b.Thm_GlobalTheory_PSer_untilt_injective_zero_and_dvd_of_norm_sh_le
-- name    : GlobalTheory.PSer.untilt_injective_zero_and_dvd_of_norm_sh_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:47:55.935645+00:00
-- url     : https://prove2.me/theorems/322b714d-0f4e-5ff7-9445-9d13a3717368
-- title:
--   PSer: untilt injective zero and dvd of norm sh le
-- statement:
--   The PSer construction uses the untilt injective zero and dvd of norm sh le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltInjectiveAndDvdOfNormLe.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltInjectiveAndDvdOfNormLe.lean#L11-L24

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_ab.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltIntegersCpEquivCompatibleUntiltStatement
import Definitions.hex_dc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltInjectiveAndDvdOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.untilt_injective_zero_and_dvd_of_norm_sh_le :
    ∀ (l : ℕ) [Fact l.Prime], (∀ x : Fl l, sh x = 0 → x = 0) ∧
      ∀ x y : Fl l, ‖sh x‖ ≤ ‖sh y‖ → y ∣ x := by sorry
