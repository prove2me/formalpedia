-- Prove2me | Theorems.hex_1a.hex_2b.Thm_CrystallineSemistableComparison_Pb_toSome_redM
-- name    : CrystallineSemistableComparison.Pb.toSome_redM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:20.366482+00:00
-- url     : https://prove2.me/theorems/1a2b8f11-bb58-5697-a094-1e66c9cb2cfd
-- title:
--   Pb: to Some red M
-- statement:
--   The Pb construction uses the to Some red M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/DividedPowerReduction/IsFirstChernThickening.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/DividedPowerReduction/IsFirstChernThickening.lean#L34-L36

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_af.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_JEqPdPow
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))

theorem CrystallineSemistableComparison.Pb.toSome_redM (r : ℤ) (c : b.R) (j : ℕ) (z : HO Q j) : toSome Q r c j (redM Q none c j z) = redM Q (some r) c j z := by sorry
