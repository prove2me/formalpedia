-- Prove2me | Theorems.hex_3d.hex_6e.Thm_GlobalTheory_T_chart_hat_coeff_bounds
-- name    : GlobalTheory.T.chart_hat_coeff_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:29:06.866944+00:00
-- url     : https://prove2.me/theorems/3d6edafd-d87d-5bac-ba5f-4248371daaa3
-- title:
--   T: chart hat coeff bounds
-- statement:
--   The T construction uses the chart hat coeff bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartHatCoeffBoundsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartHatCoeffBoundsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_26.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBounds
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_hat_coeff_bounds : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (ℓ : ℂ_[q]⟦X⟧) (t : ℂ), M.Chart ℓ → ¬ M.Small t → Bd 1 (hat M.ι ℓ (fun z => M.x (z + t))) ∧ Bd 1 (hat M.ι ℓ (fun z => M.y (z + t))) ∧ ∀ r : ℝ, r < 1 → ∃ n, 0 < n ∧ r < ‖coeff n (hat M.ι ℓ (fun z => M.x (z + t)))‖ := by sorry
