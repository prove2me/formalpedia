-- Prove2me | Theorems.hex_13.hex_fc.Thm_P2M_CrystallineSemistableComparison_fc___c_975846c5912a
-- name    : P2M_CrystallineSemistableComparison_fc___c_975846c5912a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:12.23809+00:00
-- url     : https://prove2.me/theorems/13fce59d-4db7-57b6-b0b8-dc575d3197e6
-- title:
--   P2 M Crystalline Semistable Comparison fc   c 975846c5912a: P2 M Crystalline Semistable Comparison fc   c 975846c5912a
-- statement:
--   The P2 M Crystalline Semistable Comparison fc   c 975846c5912a construction uses the P2 M Crystalline Semistable Comparison fc   c 975846c5912a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/FcIsUnitSub.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/TiltSectionUnits/FcIsUnitSub.lean#L25-L25

import Mathlib
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub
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
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]

theorem P2M_CrystallineSemistableComparison_fc___c_975846c5912a (a : ACris.ACris ℂ_[l] l) : period_ring_base.ι l (cB l a) = iC l a := by sorry

alias «CrystallineSemistableComparison».«fc_ι_c» := P2M_CrystallineSemistableComparison_fc___c_975846c5912a
