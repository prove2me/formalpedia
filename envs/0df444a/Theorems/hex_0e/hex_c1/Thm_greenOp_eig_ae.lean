-- Prove2me | Theorems.hex_0e.hex_c1.Thm_greenOp_eig_ae
-- name    : greenOp_eig_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:28:52.44779+00:00
-- url     : https://prove2.me/theorems/0ec1f82a-6897-5485-9e1e-ea0c91d14d01
-- title:
--   green Op eig ae: green Op eig ae
-- statement:
--   The green Op eig ae construction uses the green Op eig ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1285-L1291
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1285-L1291

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem greenOp_eig_ae (hw : WeightOK a A) {f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℝ}
    (hT : greenOp hw.meas hw.bound f = μ • f) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), a z * greenPotD (fun η => a η * f η) z = μ * f z := by sorry
