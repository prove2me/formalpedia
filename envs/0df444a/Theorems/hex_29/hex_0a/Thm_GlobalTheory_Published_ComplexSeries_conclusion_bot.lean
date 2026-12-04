-- Prove2me | Theorems.hex_29.hex_0a.Thm_GlobalTheory_Published_ComplexSeries_conclusion_bot
-- name    : GlobalTheory.Published.ComplexSeries.conclusion_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:31.065778+00:00
-- url     : https://prove2.me/theorems/290a4265-952e-54a5-b8fb-c6e9ed17f33e
-- title:
--   Complex Series: conclusion bot
-- statement:
--   The Complex Series construction uses the conclusion bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L103-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L103-L125

import Mathlib
import Definitions.hex_15.hex_c4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIsotropicFlagLinesUnitaryTwoTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ComplexSeries
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}

theorem GlobalTheory.Published.ComplexSeries.conclusion_bot {b : ℕ} (W' : Flag n b) (S : Subgroup (UJ ε)) (hS : S = ⊥)
    (χ : Matrix (Fin n) (Fin n) ℂ → (ℂ →L[ℂ] ℂ)) (hχ : χ 1 = 1) (s : Fin b → ℂ) (hW' : IsIsoFlag ε (fun _ => 1) W')
    (μ : Measure ↥(KG ε ⊓ S)) [IsProbabilityMeasure μ] :
    ∃ ι : indFun S (fun _ => 1) W' χ s →ₗ[ℂ] ℂ,
      IsIndModel S (KG ε ⊓ S) μ _ (fun _ => 1) ι ∧ IsIrredOn (mats S) (fun _ => (1 : ℂ →L[ℂ] ℂ)) := by sorry
