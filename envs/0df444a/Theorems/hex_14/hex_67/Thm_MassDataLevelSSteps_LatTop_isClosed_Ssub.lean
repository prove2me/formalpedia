-- Prove2me | Theorems.hex_14.hex_67.Thm_MassDataLevelSSteps_LatTop_isClosed_Ssub
-- name    : MassDataLevelSSteps.LatTop.isClosed_Ssub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:03:00.892639+00:00
-- url     : https://prove2.me/theorems/14674a75-1a20-4cc2-9086-8899d6e43e3c
-- title:
--   Lat Top: is Closed Ssub
-- statement:
--   The Lat Top construction uses the is Closed Ssub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean#L236-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/LatStab.lean#L236-L249

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

theorem MassDataLevelSSteps.LatTop.isClosed_Ssub (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) :
    IsClosed (Ssub (Fv F v) σ J P : Set (HA (Fv F v) σ J)) := by sorry
