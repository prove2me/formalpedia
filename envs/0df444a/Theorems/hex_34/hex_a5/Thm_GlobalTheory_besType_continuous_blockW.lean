-- Prove2me | Theorems.hex_34.hex_a5.Thm_GlobalTheory_besType_continuous_blockW
-- name    : GlobalTheory.besType_continuous_blockW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:32:13.376667+00:00
-- url     : https://prove2.me/theorems/34a5af3e-7f1d-506c-87a5-7add27904daf
-- title:
--   Global Theory: bes Type continuous block W
-- statement:
--   The Global Theory construction uses the bes Type continuous block W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsHarishChandraParamOfTypeOfUnitaryW.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsHarishChandraParamOfTypeOfUnitaryW.lean#L13-L20

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFrameConjUnitaryBlockEqUnitaryComplementStatement
import Definitions.hex_a5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepUStatement
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_84.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHarishChandraParamOfTypeOfUnitaryW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.besType_continuous_blockW (k r : ℕ) : Continuous (PI.UpqRep.blockW k r) := by sorry
