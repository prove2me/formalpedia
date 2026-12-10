-- Prove2me | Theorems.hex_1b.hex_22.Thm_PositivityTheory_Rg_Rsw_Kplug_k2b2_tendsto
-- name    : PositivityTheory.Rg.Rsw.Kplug.k2b2_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:14:51.984956+00:00
-- url     : https://prove2.me/theorems/1b22fdf2-d8a3-5b5c-8d10-9057175bc9a9
-- title:
--   Kplug: k2b2 tendsto
-- statement:
--   The Kplug construction uses the k2b2 tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/ContinuationPoleOrder.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/ContinuationPoleOrder.lean#L9-L27

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Definitions.hex_82.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_ContinuationPoleOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set Metric GlobalTheory.Cont
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Kplug

theorem PositivityTheory.Rg.Rsw.Kplug.k2b2_tendsto {s₀ : ℂ} : ∀ (k : ℕ) {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}, HasFPowerSeriesAt g p s₀ →
    (∀ i < k, p.coeff i = 0) → Tendsto (fun s => g s / (s - s₀) ^ k) (𝓝[≠] s₀) (𝓝 (p.coeff k)) := by sorry
