-- Prove2me | Theorems.hex_01.hex_2f.Thm_exists_sep_radius
-- name    : exists_sep_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:43.656992+00:00
-- url     : https://prove2.me/theorems/012f3833-72b7-5ac6-95ca-9ba27784bfdb
-- title:
--   exists sep radius: exists sep radius
-- statement:
--   Disjoint windows around finitely many interior points.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6188-L6210
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6188-L6210

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_sep_radius {s : Finset ℝ} {b : ℝ} (hs : ↑s ⊆ Ioo 0 b) :
    ∃ h₀ > 0, (∀ t ∈ s, Icc (t - h₀) (t + h₀) ⊆ Icc 0 b) ∧
      ∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → 2 * h₀ < |t - t'| := by sorry
