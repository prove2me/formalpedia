-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.ColSplit.continuous_sumElim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:40:32.441996+00:00
-- url     : https://prove2.me/submissions/222eaef2-b728-48c7-b000-5b7a5def0c85

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariantStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_42.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousQuotientAveragePeriodicFamilyStatement
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageSumIndexFubiniStatement
import Definitions.hex_ca.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAdelicRationalPointsCommStatement
import Definitions.hex_7a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PosMApplyNeZero
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageUnipotentBlockColumnTransformEqZe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.ColSplit
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
namespace GlobalTheory.CuspGeneric.ColSplit
theorem _root_.solution {κ₁ κ₂ : Type} : Continuous fun p : (κ₁ → Ad E) × (κ₂ → Ad E) => Sum.elim p.1 p.2 :=
  continuous_pi fun s => match s with
    | Sum.inl l => (continuous_apply l).comp continuous_fst
    | Sum.inr l => (continuous_apply l).comp continuous_snd
end GlobalTheory.CuspGeneric.ColSplit
