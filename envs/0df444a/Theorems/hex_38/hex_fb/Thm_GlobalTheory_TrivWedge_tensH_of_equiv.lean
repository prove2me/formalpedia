-- Prove2me | Theorems.hex_38.hex_fb.Thm_GlobalTheory_TrivWedge_tensH_of_equiv
-- name    : GlobalTheory.TrivWedge.tensH_of_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:01:11.486456+00:00
-- url     : https://prove2.me/theorems/38fb3062-3d70-5f64-909b-2f1ad495caa8
-- title:
--   Triv Wedge: tens H of equiv
-- statement:
--   The Triv Wedge construction uses the tens H of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L209-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L209-L233

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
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
noncomputable section
open GlobalTheory GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem GlobalTheory.TrivWedge.tensH_of_equiv (R : Rep k r) (RI : Sub (2 * r + k + 1) 0 → Rep k r)
    (U : ∀ I, R.H ≃ₗᵢ[ℂ] (RI I).H) (hU : ∀ I, ∀ g ∈ GG k r, ∀ x, U I (R.σ g x) = (RI I).σ g (U I x)) :
    ∃ io pr ep, TensH (cmp 0) (cmp 0 (Formalism.QuantumDeterminants.Hpk k r)) R RI io pr ep := by sorry
