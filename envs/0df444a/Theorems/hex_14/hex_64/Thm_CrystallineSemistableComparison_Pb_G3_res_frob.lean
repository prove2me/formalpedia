-- Prove2me | Theorems.hex_14.hex_64.Thm_CrystallineSemistableComparison_Pb_G3_res_frob
-- name    : CrystallineSemistableComparison.Pb.G3.res_frob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:49:11.516479+00:00
-- url     : https://prove2.me/theorems/1464f538-9f80-53f5-9d48-8151ea48d5ac
-- title:
--   G3: res frob
-- statement:
--   The G3 construction uses the res frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/ResiduePadicIntegersToIntegers.lean#L86-L96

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

theorem CrystallineSemistableComparison.Pb.G3.res_frob (r : Res l K) [FiniteDimensional ℚ_[l] K] : ∃ f : ℕ, 0 < f ∧ ∀ z : r.k, z ^ l ^ f = z := by sorry
