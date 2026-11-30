-- Prove2me | Theorems.hex_13.hex_53.Thm_holVec_unif
-- name    : holVec_unif
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:26.221647+00:00
-- url     : https://prove2.me/theorems/13535a8c-a632-594f-9aac-2b1c1a2e788c
-- title:
--   hol Vec unif: hol Vec unif
-- statement:
--   Uniform convergence `a_s(θ) → a_r(θ)` as `s → r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1107-L1160
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1107-L1160

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem holVec_unif (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r| < η → ∀ θ ∈ Icc 0 (2 * π),
      ‖holVec G k s θ - holVec G k r θ‖ ≤ ε := by sorry
