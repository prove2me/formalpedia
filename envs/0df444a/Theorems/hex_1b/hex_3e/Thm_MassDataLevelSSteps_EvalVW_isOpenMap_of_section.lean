-- Prove2me | Theorems.hex_1b.hex_3e.Thm_MassDataLevelSSteps_EvalVW_isOpenMap_of_section
-- name    : MassDataLevelSSteps.EvalVW.isOpenMap_of_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:52:50.987589+00:00
-- url     : https://prove2.me/theorems/1b3e85dd-0c87-5fc1-90ce-0518c14260ed
-- title:
--   Eval VW: is Open Map of section
-- statement:
--   The Eval VW construction uses the is Open Map of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L14-L25

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open MassDataLevelSSteps.EvalVW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures

theorem MassDataLevelSSteps.EvalVW.isOpenMap_of_section {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ContinuousMul G] (π : G →* H) (s : H → G) (hs : Continuous s) (hπ : ∀ y, π (s y) = y) :
    IsOpenMap π := by sorry
