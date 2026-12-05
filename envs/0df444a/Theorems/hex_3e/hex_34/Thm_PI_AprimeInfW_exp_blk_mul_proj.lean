-- Prove2me | Theorems.hex_3e.hex_34.Thm_PI_AprimeInfW_exp_blk_mul_proj
-- name    : PI.AprimeInfW.exp_blk_mul_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:04.980031+00:00
-- url     : https://prove2.me/theorems/3e344878-4240-5290-8c7c-2fc43b1ba98a
-- title:
--   Aprime Inf W: exp blk mul proj
-- statement:
--   The Aprime Inf W construction uses the exp blk mul proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L163-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L163-L172

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}

theorem PI.AprimeInfW.exp_blk_mul_proj (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, (i ∉ S ∨ j ∉ S) → M i j = 0) :
    NormedSpace.exp M * Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) =
      Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) := by sorry
