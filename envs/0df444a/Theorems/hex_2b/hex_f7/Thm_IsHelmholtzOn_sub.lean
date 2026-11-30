-- Prove2me | Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
-- name    : IsHelmholtzOn.sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:32:33.718356+00:00
-- url     : https://prove2.me/theorems/2bf738b1-ce0c-59c1-b99c-b25b1ec43148
-- title:
--   Is Helmholtz On: sub
-- statement:
--   The Is Helmholtz On construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2334-L2344
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2334-L2344

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem IsHelmholtzOn.sub {k : ℝ} {ψ φ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hψ : IsHelmholtzOn k ψ Ω) (hφ : IsHelmholtzOn k φ Ω) :
    IsHelmholtzOn k (fun z => ψ z - φ z) Ω := by sorry
