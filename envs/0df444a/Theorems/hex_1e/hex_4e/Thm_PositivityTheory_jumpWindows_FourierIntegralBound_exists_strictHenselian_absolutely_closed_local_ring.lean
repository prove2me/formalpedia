-- Prove2me | Theorems.hex_1e.hex_4e.Thm_PositivityTheory_jumpWindows_FourierIntegralBound_exists_strictHenselian_absolutely_closed_local_ring
-- name    : PositivityTheory.jumpWindows.FourierIntegralBound.exists_strictHenselian_absolutely_closed_local_ring
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:26:52.091586+00:00
-- url     : https://prove2.me/theorems/1e4ee019-e5c3-5b60-82ec-e33956f0f4e0
-- title:
--   Fourier Integral Bound: exists strict Henselian absolutely closed local ring
-- statement:
--   The Fourier Integral Bound construction uses the exists strict Henselian absolutely closed local ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean#L53-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/FourierIntegralBound.lean#L53-L78

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_3e.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementC
import Definitions.hex_c4.hex_42.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_FourierIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.FourierIntegralBound
open Real
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.jumpWindows.FourierIntegralBound.exists_strictHenselian_absolutely_closed_local_ring [FiniteDimensional ℝ V] (β : V →L[ℝ] V →L[ℝ] ℝ)
    (hβ : ∀ y, (∀ x, β x y = 0) → y = 0) :
    ∃ (d : ℕ) (b : Fin d → V) (K : ℝ), 0 ≤ K ∧
      ∀ y, ‖y‖ ≤ K * ‖(fun i => β (b i) y : Fin d → ℝ)‖ := by sorry
