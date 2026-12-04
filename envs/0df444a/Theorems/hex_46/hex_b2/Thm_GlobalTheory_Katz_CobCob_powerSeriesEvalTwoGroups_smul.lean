-- Prove2me | Theorems.hex_46.hex_b2.Thm_GlobalTheory_Katz_CobCob_powerSeriesEvalTwoGroups_smul
-- name    : GlobalTheory.Katz.CobCob.powerSeriesEvalTwoGroups_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:40:32.507343+00:00
-- url     : https://prove2.me/theorems/46b273e6-4d17-56be-9c2b-b129222e3a6f
-- title:
--   Cob Cob: power Series Eval Two Groups smul
-- statement:
--   The Cob Cob construction uses the power Series Eval Two Groups smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryTwoCoboundaryOne.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryTwoCoboundaryOne.lean#L64-L66

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CobCob
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.CobCob.powerSeriesEvalTwoGroups_smul {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (r : R) (c : MvPowerSeries (Fin d ⊕ Fin d) R) :
    at2 (r • c) u v = r • at2 c u v := by sorry
