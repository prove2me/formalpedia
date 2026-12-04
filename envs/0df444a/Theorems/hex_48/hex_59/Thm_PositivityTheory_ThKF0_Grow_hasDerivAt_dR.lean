-- Prove2me | Theorems.hex_48.hex_59.Thm_PositivityTheory_ThKF0_Grow_hasDerivAt_dR
-- name    : PositivityTheory.ThKF0.Grow.hasDerivAt_dR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:42:56.809126+00:00
-- url     : https://prove2.me/theorems/485921ce-7e33-5fd4-922e-2cbe6668de6e
-- title:
--   Grow: has Deriv At d R
-- statement:
--   The Grow construction uses the has Deriv At d R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L194-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ContinuousOfMem.lean#L194-L197

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem PositivityTheory.ThKF0.Grow.hasDerivAt_dR {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w : V F κ × V F κ) {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ)
    (x : κ → AF F) : HasDerivAt (fun t : ℝ => schr ψ (emb (t • w)) Φ x) (dR ψ w Φ x) 0 := by sorry
