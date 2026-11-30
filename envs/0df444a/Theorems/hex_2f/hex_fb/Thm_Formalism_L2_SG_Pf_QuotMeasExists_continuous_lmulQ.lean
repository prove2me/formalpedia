-- Prove2me | Theorems.hex_2f.hex_fb.Thm_Formalism_L2_SG_Pf_QuotMeasExists_continuous_lmulQ
-- name    : Formalism.L2.SG.Pf.QuotMeasExists.continuous_lmulQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:38.49294+00:00
-- url     : https://prove2.me/theorems/2ffb3c84-3199-4ce1-af1c-21207ad5b575
-- title:
--   Quot Meas Exists: continuous lmul Q
-- statement:
--   The Quot Meas Exists construction uses the continuous lmul Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean#L132-L134

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Theorems.hex_18.hex_0d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_lmulQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
variable {G S : Set (Matrix (Fin m) (Fin m) ℂ)}

theorem Formalism.L2.SG.Pf.QuotMeasExists.continuous_lmulQ (a : Matrix (Fin m) (Fin m) ℂ) : Continuous (PI.lmulQ (m := m) a) := by sorry
