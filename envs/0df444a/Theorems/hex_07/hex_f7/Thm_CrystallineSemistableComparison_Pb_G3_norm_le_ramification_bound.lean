-- Prove2me | Theorems.hex_07.hex_f7.Thm_CrystallineSemistableComparison_Pb_G3_norm_le_ramification_bound
-- name    : CrystallineSemistableComparison.Pb.G3.norm_le_ramification_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:50:34.407633+00:00
-- url     : https://prove2.me/theorems/07f7bdf2-5474-5106-b861-f79b4127fcbc
-- title:
--   G3: norm le ramification bound
-- statement:
--   The G3 construction uses the norm le ramification bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L112-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L112-L153

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Pb.G3.norm_le_ramification_bound [FiniteDimensional ℚ_[l] K] (x : K) (hx : ‖(x : PadicAlgCl l)‖ < 1) :
    ‖(x : PadicAlgCl l)‖ ≤ (l : ℝ) ^ (-(1 : ℝ) / Module.finrank ℚ_[l] K) := by sorry
