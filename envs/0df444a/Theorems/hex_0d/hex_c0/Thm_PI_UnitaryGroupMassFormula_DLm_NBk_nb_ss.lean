-- Prove2me | Theorems.hex_0d.hex_c0.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ss
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.nb_ss
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:34.911164+00:00
-- url     : https://prove2.me/theorems/0dc08821-dd9b-50b7-817d-89b7d5748a1f
-- title:
--   NBk: nb ss
-- statement:
--   The NBk construction uses the nb ss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L195-L196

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

theorem PI.UnitaryGroupMassFormula.DLm.NBk.nb_ss (a b : Fin r) : unipotentBlockMatrix k r Bm S (esI k r a) (esI k r b) = if a = b then 1 else 0 := by sorry
