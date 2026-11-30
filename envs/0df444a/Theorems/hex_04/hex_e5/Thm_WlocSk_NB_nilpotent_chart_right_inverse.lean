-- Prove2me | Theorems.hex_04.hex_e5.Thm_WlocSk_NB_nilpotent_chart_right_inverse
-- name    : WlocSk.NB.nilpotent_chart_right_inverse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:01:46.208284+00:00
-- url     : https://prove2.me/theorems/04e56e0d-b22a-5493-9613-ff1cffe476eb
-- title:
--   NB: nilpotent chart right inverse
-- statement:
--   The NB construction uses the nilpotent chart right inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L343-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L343-L382

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}

theorem WlocSk.NB.nilpotent_chart_right_inverse (x : CI k r → ℂ) (s : Fin r → ℝ) : psiC (phi0 x s) = x ∧ psiR (phi0 x s) = s := by sorry
