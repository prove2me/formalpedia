-- Prove2me | Theorems.hex_18.hex_d5.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_es_fromCols
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_fromCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:38:55.747883+00:00
-- url     : https://prove2.me/theorems/18d59139-e227-5bb9-b0fb-427fb346a536
-- title:
--   Word Ind Pf: es from Cols
-- statement:
--   The Word Ind Pf construction uses the es from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean#L73-L77

import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_f9.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordInductionOfPartsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.es_fromCols {m n₁ n₂ : Type} {A : P → Matrix m n₁ ℂ} {B' : P → Matrix m n₂ ℂ} (hA : ES A s) (hB : ES B' s) :
    ES (fun x => Matrix.fromCols (A x) (B' x)) s := by sorry
