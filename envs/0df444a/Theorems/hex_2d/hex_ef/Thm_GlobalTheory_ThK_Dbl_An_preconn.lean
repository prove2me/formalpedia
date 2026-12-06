-- Prove2me | Theorems.hex_2d.hex_ef.Thm_GlobalTheory_ThK_Dbl_An_preconn
-- name    : GlobalTheory.ThK.Dbl.An.preconn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:57.69396+00:00
-- url     : https://prove2.me/theorems/2defe51e-0c50-5eed-a976-495f4e0f335d
-- title:
--   An: preconn
-- statement:
--   The An construction uses the preconn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L160-L165

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}

theorem GlobalTheory.ThK.Dbl.An.preconn {U : Set ℂ} (hU : ∀ s, ∀ᶠ z in 𝓝[≠] s, z ∈ U) : IsPreconnected U := by sorry
