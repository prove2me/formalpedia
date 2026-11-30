-- Prove2me | Theorems.hex_43.hex_39.Thm_norm_holA_sub_le
-- name    : norm_holA_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:26:25.013006+00:00
-- url     : https://prove2.me/theorems/43395618-1542-583b-b21b-b693c6f79df1
-- title:
--   norm hol A sub le: norm hol A sub le
-- statement:
--   Continuity of `r ↦ A_r` in operator norm.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1545-L1654
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1545-L1654

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem norm_holA_sub_le (hG : DifferentiableOn ℂ G (ball 0 1)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r₀| < η → ∀ k' : ℝ, |k' - k| < η →
      ‖holA G k' s - holA G k r₀‖ ≤ ε := by sorry
