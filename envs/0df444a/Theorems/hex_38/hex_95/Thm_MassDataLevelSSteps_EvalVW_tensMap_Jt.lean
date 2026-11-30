-- Prove2me | Theorems.hex_38.hex_95.Thm_MassDataLevelSSteps_EvalVW_tensMap_Jt
-- name    : MassDataLevelSSteps.EvalVW.tensMap_Jt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:12.221325+00:00
-- url     : https://prove2.me/theorems/3895c321-9799-586b-bc01-97a015264ac8
-- title:
--   Eval VW: tens Map Jt
-- statement:
--   The Eval VW construction uses the tens Map Jt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/EvalVOpen.lean#L74-L82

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
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
variable (j : R' →ₗ[F] R)
variable {j}

theorem MassDataLevelSSteps.EvalVW.tensMap_Jt (φ : R →ₐ[F] R') (hφ : ∀ x, φ (j x) = x) (x : R' ⊗[F] E) :
    tensMap (E := E) φ (Jt j x) = x := by sorry
