-- Prove2me | Theorems.hex_02.hex_2a.Thm_dirichletEnergy_pullback_le
-- name    : dirichletEnergy_pullback_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:57:20.422146+00:00
-- url     : https://prove2.me/theorems/022a3ac3-900c-41bb-8389-f65316adb316
-- title:
--   dirichlet Energy pullback le: dirichlet Energy pullback le
-- statement:
--   Energy of a conformal pullback: `E(u ∘ Φ) ≤ E(u)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7603-L7647
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7603-L7647

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem dirichletEnergy_pullback_le {Ω : Set ℂ} (hΩ : IsOpen Ω) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ Ω) (hinj : InjOn Φ Ω) {u : ℂ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ∀ z, z ∉ Ω → Ω.indicator (fun z => u (Φ z)) =ᶠ[𝓝 z] 0) :
    dirichletEnergy (Ω.indicator (fun z => u (Φ z))) ≤ dirichletEnergy u := by sorry
