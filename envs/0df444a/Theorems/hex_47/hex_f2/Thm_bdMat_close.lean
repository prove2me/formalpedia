-- Prove2me | Theorems.hex_47.hex_f2.Thm_bdMat_close
-- name    : bdMat_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:38:31.148856+00:00
-- url     : https://prove2.me/theorems/47f26e7a-12ce-5150-bbde-deb729814552
-- title:
--   bd Mat close: bd Mat close
-- statement:
--   Entrywise stability of `bdMat` under uniform perturbation of the boundary data.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2481-L2515
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2481-L2515

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem bdMat_close {m : ℕ} (h d h' d' : Fin m → ℝ → ℂ) (hh : ∀ i, Continuous (h i))
    (hd : ∀ i, Continuous (d i)) (hh' : ∀ i, Continuous (h' i)) (hd' : ∀ i, Continuous (d' i))
    (C : ℝ) {B ε : ℝ} (hB : ∀ i, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖h i θ‖ ≤ B ∧ ‖d i θ‖ ≤ B)
    (hε : ∀ i, ∀ θ ∈ Icc (0 : ℝ) (2 * π), ‖h' i θ - h i θ‖ ≤ ε ∧ ‖d' i θ - d i θ‖ ≤ ε)
    (hε1 : ε ≤ 1) (i j : Fin m) :
    ‖bdMat h' d' C i j - bdMat h d C i j‖ ≤ (1 + |C|) * ((2 * B + 1) * ε) * (2 * π) := by sorry
