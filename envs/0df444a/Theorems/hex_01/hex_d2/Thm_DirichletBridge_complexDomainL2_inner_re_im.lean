-- Prove2me | Theorems.hex_01.hex_d2.Thm_DirichletBridge_complexDomainL2_inner_re_im
-- name    : DirichletBridge.complexDomainL2_inner_re_im
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:02.437211+00:00
-- url     : https://prove2.me/theorems/01d2b3c2-bbaa-4a1c-9734-5dcf9187f2ca
-- title:
--   Dirichlet Bridge: complex Domain L2 inner re im
-- statement:
--   The Dirichlet Bridge construction uses the complex Domain L2 inner re im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6950-L6962
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6950-L6962

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexDomainL2_inner_re_im (Ω : Set ℂ) (f g : ComplexDomainL2 Ω) :
    ⟪f, g⟫_ℂ =
      (⟪reL2 Ω f, reL2 Ω g⟫_ℝ + ⟪imL2 Ω f, imL2 Ω g⟫_ℝ : ℝ) +
        Complex.I * (⟪reL2 Ω f, imL2 Ω g⟫_ℝ - ⟪imL2 Ω f, reL2 Ω g⟫_ℝ : ℝ) := by sorry
