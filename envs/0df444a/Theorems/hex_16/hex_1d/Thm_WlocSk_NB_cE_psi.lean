-- Prove2me | Theorems.hex_16.hex_1d.Thm_WlocSk_NB_cE_psi
-- name    : WlocSk.NB.cE_psi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:15:01.22793+00:00
-- url     : https://prove2.me/theorems/161d2577-0730-597e-a573-211c225988f9
-- title:
--   NB: c E psi
-- statement:
--   The NB construction uses the c E psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L433-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean#L433-L461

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

theorem WlocSk.NB.cE_psi {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cE (psiC g) = bE g := by sorry
