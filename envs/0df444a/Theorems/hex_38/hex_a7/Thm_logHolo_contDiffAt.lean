-- Prove2me | Theorems.hex_38.hex_a7.Thm_logHolo_contDiffAt
-- name    : logHolo_contDiffAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:02.683707+00:00
-- url     : https://prove2.me/theorems/38a7f454-a561-5a05-8d32-dec42e9b83a7
-- title:
--   log Holo cont Diff At: log Holo cont Diff At
-- statement:
--   `logHolo` is smooth on `B(c, r)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5721-L5727
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5721-L5727

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem logHolo_contDiffAt (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (logHolo G a c) w := by sorry
