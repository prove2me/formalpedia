-- Prove2me | Theorems.hex_18.hex_29.Thm_pullback_test
-- name    : pullback_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:38.132883+00:00
-- url     : https://prove2.me/theorems/1829ab03-e2fd-5353-aca8-29af3c6edd8b
-- title:
--   pullback test: pullback test
-- statement:
--   Pullbacks of test functions by biholomorphisms are test functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8474-L8508
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8474-L8508

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {Ω Ω' : Set ℂ} {Φ Ψ : ℂ → ℂ}

theorem pullback_test (hΩ : IsOpen Ω) (hΦ : DifferentiableOn ℂ Φ Ω) (hΨ : ContinuousOn Ψ Ω')
    (hΨmaps : MapsTo Ψ Ω' Ω) (hΨΦ : ∀ z ∈ Ω, Φ z ∈ Ω' ∧ Ψ (Φ z) = z) {u : ℂ → ℝ}
    (hu : u ∈ testFunctions Ω') :
    pullbackLin Ω Φ u ∈ testFunctions Ω ∧
      ∀ z, z ∉ Ω → Ω.indicator (fun z => u (Φ z)) =ᶠ[𝓝 z] 0 := by sorry
