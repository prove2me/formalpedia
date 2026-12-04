-- Prove2me | Theorems.hex_07.hex_55.Thm_GlobalTheory_PSer_pw_natCast_eq_pow
-- name    : GlobalTheory.PSer.pw_natCast_eq_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:17.354545+00:00
-- url     : https://prove2.me/theorems/0755cb83-a1ef-58af-ab53-4e7bf38409f5
-- title:
--   PSer: pw nat Cast eq pow
-- statement:
--   The PSer construction uses the pw nat Cast eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisSeriesTermsMemPrimePow.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisSeriesTermsMemPrimePow.lean#L9-L16

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_0f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmPowDvd
import Definitions.hex_58.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisSeriesTermsMemPrimePow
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

theorem GlobalTheory.PSer.pw_natCast_eq_pow (l : ℕ) [Fact l.Prime] (n : ℕ) (x : Fl l) : pw (n : ℤ) x = x ^ l ^ n := by sorry
