-- Prove2me | Theorems.hex_48.hex_bc.Thm_logHolo_eq_re
-- name    : logHolo_eq_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:57.858658+00:00
-- url     : https://prove2.me/theorems/48bc7923-11fb-5e4e-abaf-3b4a0725dd6e
-- title:
--   log Holo eq re: log Holo eq re
-- statement:
--   The log Holo eq re construction uses the log Holo eq re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5684-L5707
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5684-L5707

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem logHolo_eq_re (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) :
    logHolo G a c w = (logHoloC G a c w).re := by sorry
