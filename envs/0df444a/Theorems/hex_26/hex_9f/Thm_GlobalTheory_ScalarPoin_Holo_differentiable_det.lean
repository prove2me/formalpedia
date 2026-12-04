-- Prove2me | Theorems.hex_26.hex_9f.Thm_GlobalTheory_ScalarPoin_Holo_differentiable_det
-- name    : GlobalTheory.ScalarPoin.Holo.differentiable_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:24:05.189492+00:00
-- url     : https://prove2.me/theorems/269f2430-17a1-54b5-93c0-21229d966b0e
-- title:
--   Holo: differentiable det
-- statement:
--   The Holo construction uses the differentiable det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerDifferentiableOn.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerDifferentiableOn.lean#L12-L16

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_3a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin GlobalTheory.ScalarPoin.Holo
open Matrix
open scoped ComplexOrder
noncomputable section

theorem GlobalTheory.ScalarPoin.Holo.differentiable_det {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {n : Type*} [Fintype n]
    [DecidableEq n] (f : F → Matrix n n ℂ) (hf : ∀ i j, Differentiable ℂ fun x => f x i j) :
    Differentiable ℂ fun x => (f x).det := by sorry
