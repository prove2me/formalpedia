-- Prove2me | Theorems.hex_45.hex_9a.Thm_GlobalTheory_TrivWedge_exists_equiv
-- name    : GlobalTheory.TrivWedge.exists_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:01:44.492157+00:00
-- url     : https://prove2.me/theorems/459a8582-493b-5e73-8051-a0fa841ed2d6
-- title:
--   Triv Wedge: exists equiv
-- statement:
--   The Triv Wedge construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L150-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L150-L203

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

theorem GlobalTheory.TrivWedge.exists_equiv (hH : HypsG) {ε : Fin (2 * r + k + 1) → Bool} {κ ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : Mx k r → Matrix ι ι ℂ} {S : Rep k r} {mS : Fin (2 * r + k + 1) → ℝ}
    (hS : S.IsDG ε mS) {RI1 RI2 : κ → Rep k r} {io1 : ∀ I, ι → (RI1 I).H → S.H} {pr1 : ∀ I, ι → S.H → (RI1 I).H}
    {io2 : ∀ I, ι → (RI2 I).H → S.H} {pr2 : ∀ I, ι → S.H → (RI2 I).H}
    (h1 : TensRaw ρ S RI1 io1 pr1) (h2 : TensRaw ρ S RI2 io2 pr2) {m1 m2 : κ → Fin (2 * r + k + 1) → ℝ}
    (hd1 : ∀ I, (RI1 I).IsDG ε (m1 I)) (hd2 : ∀ I, (RI2 I).IsDG ε (m2 I)) (a : κ)
    (hne : ∀ s, s ≠ a → m1 a ≠ m2 s) :
    ∃ U : (RI1 a).H ≃ₗᵢ[ℂ] (RI2 a).H, ∀ g ∈ GG k r, ∀ x, U ((RI1 a).σ g x) = (RI2 a).σ g (U x) := by sorry
