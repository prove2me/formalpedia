-- Prove2me | Theorems.hex_24.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_mid_sum
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.mid_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:32:34.470722+00:00
-- url     : https://prove2.me/theorems/24613ffe-311f-5837-8ec6-5807fa4c992f
-- title:
--   NBk: mid sum
-- statement:
--   The NBk construction uses the mid sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L221-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L221-L227

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)

theorem PI.UnitaryGroupMassFormula.DLm.NBk.mid_sum (a b : Fin r) :
    ∑ j, star (-(hW k j) * star (Bm a j)) * (hW k j * (-(hW k j) * star (Bm b j))) =
      (Bm * Matrix.diagonal (hW k) * Bmᴴ) a b := by sorry
