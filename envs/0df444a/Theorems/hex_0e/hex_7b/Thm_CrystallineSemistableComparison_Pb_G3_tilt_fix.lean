-- Prove2me | Theorems.hex_0e.hex_7b.Thm_CrystallineSemistableComparison_Pb_G3_tilt_fix
-- name    : CrystallineSemistableComparison.Pb.G3.tilt_fix
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:06:40.977586+00:00
-- url     : https://prove2.me/theorems/0e7ba715-fcab-5ac5-9790-6fbf534e9d53
-- title:
--   G3: tilt fix
-- statement:
--   The G3 construction uses the tilt fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/NormLLtOne.lean#L19-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/FrobeniusNormBounds/NormLLtOne.lean#L19-L66

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_43.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_WFixAlg
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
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
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Pb.G3.tilt_fix (r : Res l K) (σ : Gal(PadicAlgCl l/K)) (c : r.k) (f : ℕ) (hf : 0 < f) (hc : c ^ (l ^ f) = c) :
    preTiltMap l (galCp σ : ℂ_[l] →+* ℂ_[l]) (AInf.norm_galCp_toRingHom σ) (r.s c) = r.s c := by sorry
