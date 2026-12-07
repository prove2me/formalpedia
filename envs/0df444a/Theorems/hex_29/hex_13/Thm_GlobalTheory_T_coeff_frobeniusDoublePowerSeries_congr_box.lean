-- Prove2me | Theorems.hex_29.hex_13.Thm_GlobalTheory_T_coeff_frobeniusDoublePowerSeries_congr_box
-- name    : GlobalTheory.T.coeff_frobeniusDoublePowerSeries_congr_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:59.65442+00:00
-- url     : https://prove2.me/theorems/2913700d-1c53-5aa0-9cf1-b170b0b62534
-- title:
--   T: coeff frobenius Double Power Series congr box
-- statement:
--   The T construction uses the coeff frobenius Double Power Series congr box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffFrobeniusDoublePowerSeriesCongrBoxStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffFrobeniusDoublePowerSeriesCongrBoxStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBox
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_ad.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffFrobeniusDoublePowerSeriesCongrBoxStatement
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_frobeniusDoublePowerSeries_congr_box : ∀ (l : ℕ) [Fact l.Prime] (K : Type) [NormedField K] (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧), (∀ f : K⟦X⟧, φ₂ (C f) = C (frob K l f)) → φ₂ X = (C X + X) ^ l - C (X ^ l) → ∀ (i n : ℕ) (G H : K⟦X⟧⟦X⟧), (∀ i' ≤ i, ∀ n' ≤ n, coeff n' (coeff i' G) = coeff n' (coeff i' H)) → coeff n (coeff i (φ₂ G)) = coeff n (coeff i (φ₂ H)) := by sorry
