-- Prove2me | Theorems.hex_21.hex_39.Thm_GlobalTheory_GenSubDeg_genSub_coeff_le
-- name    : GlobalTheory.GenSubDeg.genSub_coeff_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:19:41.351949+00:00
-- url     : https://prove2.me/theorems/21396876-b0c7-59a2-a680-5eeca4bc5c98
-- title:
--   Gen Sub Deg: gen Sub coeff le
-- statement:
--   The Gen Sub Deg construction uses the gen Sub coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRowSubstitutionCoeffExponentLeDegree.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRowSubstitutionCoeffExponentLeDegree.lean#L11-L30

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeAevalLeOfDegLeOne
import Definitions.hex_4b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowSubstitutionCoeffExponentLeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
open GlobalTheory GlobalTheory.GenSubDeg

theorem GlobalTheory.GenSubDeg.genSub_coeff_le : ∀ (O : Type) [CommRing O] (N : ℕ) (D : ℕ) (f : MvPolynomial (Fin N × Fin N) O), f.totalDegree ≤ D → ∀ m, (GlobalTheory.HighWt.genSub O N f).coeff m ≠ 0 → ∀ v, m v ≤ D := by sorry
