-- Prove2me | Theorems.hex_11.hex_65.Thm_PositivityTheory_ThKF0_Grow_nsq_sum_le
-- name    : PositivityTheory.ThKF0.Grow.nsq_sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:40:14.633356+00:00
-- url     : https://prove2.me/theorems/11656837-04fd-5a93-a4a9-783a1df908b7
-- title:
--   Grow: nsq sum le
-- statement:
--   The Grow construction uses the nsq sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L203-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowInt.lean#L203-L210

import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_15.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowInt
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
omit [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.nsq_sum_le (μ : @Measure (κ → AF F) (borel _)) {ι : Type} (s : Finset ι) (Θ : ι → (κ → AF F) → ℂ)
    (h : ∀ j, Continuous (Θ j)) : nsq μ (∑ j ∈ s, Θ j) ≤ 2 ^ s.card * ∑ j ∈ s, nsq μ (Θ j) := by sorry
