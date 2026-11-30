-- Prove2me | Theorems.hex_0a.hex_b1.Thm_WlocSk_NB_continuous_nilpotent_chart
-- name    : WlocSk.NB.continuous_nilpotent_chart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:01:55.674289+00:00
-- url     : https://prove2.me/theorems/0ab17186-eb0f-5438-8f93-a243694f0091
-- title:
--   NB: continuous nilpotent chart
-- statement:
--   The NB construction uses the continuous nilpotent chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L596-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L596-L604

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

theorem WlocSk.NB.continuous_nilpotent_chart : Continuous fun t : (CI k r → ℂ) × (Fin r → ℝ) => phi0 t.1 t.2 := by sorry
