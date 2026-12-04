-- Prove2me | Theorems.hex_29.hex_58.Thm_GlobalTheory_Published_ComplexSeries_pairing_rho_seven
-- name    : GlobalTheory.Published.ComplexSeries.pairing_rho_seven
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:15.784677+00:00
-- url     : https://prove2.me/theorems/29589486-944e-5b2c-a5fd-e491a9baebb4
-- title:
--   Complex Series: pairing rho seven
-- statement:
--   The Complex Series construction uses the pairing rho seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean#L127-L131

import Mathlib
import Definitions.hex_15.hex_c4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIsotropicFlagLinesUnitaryTwoTwo
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing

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

theorem GlobalTheory.Published.ComplexSeries.pairing_rho_seven (x : ℝ) : pairing (fun _ : Fin 3 => 1) (rho 7 fun _ => 1) ![0, x, -x] = 2 * x := by sorry
