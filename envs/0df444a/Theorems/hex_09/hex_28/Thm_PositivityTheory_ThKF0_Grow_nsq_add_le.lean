-- Prove2me | Theorems.hex_09.hex_28.Thm_PositivityTheory_ThKF0_Grow_nsq_add_le
-- name    : PositivityTheory.ThKF0.Grow.nsq_add_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:22.396287+00:00
-- url     : https://prove2.me/theorems/0928f1cf-2a4f-5098-a0f7-ff61d0e9147d
-- title:
--   Grow: nsq add le
-- statement:
--   The Grow construction uses the nsq add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L75-L82

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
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
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem PositivityTheory.ThKF0.Grow.nsq_add_le (μ : @Measure (κ → AF F) (borel _)) {Φ : (κ → AF F) → ℂ} (hΦ : Continuous Φ) (Ψ : (κ → AF F) → ℂ) :
    nsq μ (Φ + Ψ) ≤ 2 * nsq μ Φ + 2 * nsq μ Ψ := by sorry
