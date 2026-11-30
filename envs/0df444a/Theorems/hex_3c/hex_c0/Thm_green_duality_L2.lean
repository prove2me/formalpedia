-- Prove2me | Theorems.hex_3c.hex_c0.Thm_green_duality_L2
-- name    : green_duality_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:10.890156+00:00
-- url     : https://prove2.me/theorems/3cc020b9-49ab-53e7-b181-3cb7f9bdc975
-- title:
--   green duality L2: green duality L2
-- statement:
--   Duality for two `L²` densities: `∫_𝔻 χ · G f = ∫_𝔻 f · G χ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6753-L6793
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6753-L6793

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem green_duality_L2 {f χ : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hfm : StronglyMeasurable f)
    (hχ : MemLp χ 2 (volume.restrict (ball (0 : ℂ) 1))) (hχm : StronglyMeasurable χ) :
    ∫ w, χ w * greenPotD f w ∂(volume.restrict (ball (0 : ℂ) 1)) = ∫ η, f η * greenPotD χ η ∂(volume.restrict (ball (0 : ℂ) 1)) := by sorry
