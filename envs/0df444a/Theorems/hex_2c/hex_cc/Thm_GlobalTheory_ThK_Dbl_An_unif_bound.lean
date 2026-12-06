-- Prove2me | Theorems.hex_2c.hex_cc.Thm_GlobalTheory_ThK_Dbl_An_unif_bound
-- name    : GlobalTheory.ThK.Dbl.An.unif_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:41:13.250073+00:00
-- url     : https://prove2.me/theorems/2ccc6ca9-80be-5368-a649-27e78172f0ce
-- title:
--   An: unif bound
-- statement:
--   The An construction uses the unif bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L12-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/RegOfBound.lean#L12-L66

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

theorem GlobalTheory.ThK.Dbl.An.unif_bound (h1 : ∀ x, 1 ≤ h x) {V : Submodule ℂ (X → ℂ)} (hV : ∀ f ∈ V, ∃ (C : ℝ) (N : ℕ), ∀ x, ‖f x‖ ≤ C * h x ^ N)
    {D : Set ℂ} {H : ℂ → V} (hb : ∀ μ : V →ₗ[ℂ] ℂ, (∀ N : ℕ, ∃ C : ℝ, ∀ f : V, (∀ x, ‖f.1 x‖ ≤ h x ^ N) → ‖μ f‖ ≤ C) →
      ∃ C, ∀ s ∈ D, ‖μ (H s)‖ ≤ C) : ∃ (C : ℝ) (N : ℕ), ∀ s ∈ D, ∀ x, ‖(H s).1 x‖ ≤ C * h x ^ N := by sorry
