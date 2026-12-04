-- Prove2me | Theorems.hex_41.hex_39.Thm_CrystallineSemistableComparison_PAlg_dp_mapAcr
-- name    : CrystallineSemistableComparison.PAlg.dp_mapAcr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:45:43.922824+00:00
-- url     : https://prove2.me/theorems/4139f645-f2c8-598c-842b-b2b560c3570a
-- title:
--   PAlg: dp map Acr
-- statement:
--   The PAlg construction uses the dp map Acr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/TwistAcrisZeroPreservesFiltration.lean#L82-L84

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
variable {A} {B : PAlg l}

theorem CrystallineSemistableComparison.PAlg.dp_mapAcr (f : A ⟶ B) (n : ℕ) : DividedPowers.IsDPMorphism (A.pdFil n) (B.pdFil n) (mapAcr f n) := by sorry
