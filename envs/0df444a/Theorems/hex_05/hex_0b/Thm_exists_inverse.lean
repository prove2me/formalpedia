-- Prove2me | Theorems.hex_05.hex_0b.Thm_exists_inverse
-- name    : exists_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:52.622885+00:00
-- url     : https://prove2.me/theorems/050b7c79-8d0a-5e28-9db3-421515694de6
-- title:
--   exists inverse: exists inverse
-- statement:
--   Inverse of a bijective holomorphic map onto the disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2813-L2848
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2813-L2848

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem exists_inverse {Ω : Set ℂ} (hΩ : IsOpen Ω) (hUc : IsPreconnected Ω) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f Ω) (hfinj : InjOn f Ω) (hmaps : MapsTo f Ω (ball 0 1))
    (hsurj : SurjOn f Ω (ball 0 1)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      G '' ball 0 1 = Ω := by sorry
