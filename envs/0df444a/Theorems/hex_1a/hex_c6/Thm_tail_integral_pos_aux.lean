-- Prove2me | Theorems.hex_1a.hex_c6.Thm_tail_integral_pos_aux
-- name    : tail_integral_pos_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:13.031131+00:00
-- url     : https://prove2.me/theorems/1ac684e0-25de-51cb-88d0-448c01f6cbf4
-- title:
--   tail integral pos aux: tail integral pos aux
-- statement:
--   Positivity of the tail integral `∫₀¹ τ_m(L_{r,k}) dr`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1732-L1756
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1732-L1756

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

theorem tail_integral_pos_aux (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : 0 < k) (m : ℕ) :
    0 < ∫⁻ r in Ico 0 1, spectralTail m (holL G k r) := by sorry
