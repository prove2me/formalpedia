-- Prove2me | Theorems.hex_2e.hex_2a.Thm_CrystallineSemistableComparison_PAlg_algebraMap_WL_injective
-- name    : CrystallineSemistableComparison.PAlg.algebraMap_WL_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:51.750317+00:00
-- url     : https://prove2.me/theorems/2e2ab81c-b25f-5d7b-af04-2060f05ed82b
-- title:
--   PAlg: algebra Map WL injective
-- statement:
--   The PAlg construction uses the algebra Map WL injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ConstantCoeffSurjective.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ConstantCoeffSurjective.lean#L49-L50

import Mathlib
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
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
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem CrystallineSemistableComparison.PAlg.algebraMap_WL_injective : Function.Injective (algebraMap A.W (WL l A.A)) := by sorry
