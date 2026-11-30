-- Prove2me | Theorems.hex_19.hex_4e.Thm_P2M_GlobalTheory_PSer_PwLaws_sh_pow__e1b20480321c
-- name    : P2M_GlobalTheory_PSer_PwLaws_sh_pow__e1b20480321c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:32:00.613482+00:00
-- url     : https://prove2.me/theorems/194ebdb9-c57a-4538-a4fd-e5c1fbef77ff
-- title:
--   P2 M Global Theory PSer Pw Laws sh pow  e1b20480321c: P2 M Global Theory PSer Pw Laws sh pow  e1b20480321c
-- statement:
--   The P2 M Global Theory PSer Pw Laws sh pow  e1b20480321c construction uses the P2 M Global Theory PSer Pw Laws sh pow  e1b20480321c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltFrobeniusIntegerPowerLaws.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltFrobeniusIntegerPowerLaws.lean#L25-L26

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_10.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltFrobeniusIntegerPowerLaws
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
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.PwLaws
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_PSer_PwLaws_sh_pow__e1b20480321c (x : Fl l) (m : ℕ) : sh (x ^ m) = sh x ^ m := by sorry

alias «GlobalTheory».«PSer».«PwLaws».«sh_pow'» := P2M_GlobalTheory_PSer_PwLaws_sh_pow__e1b20480321c
