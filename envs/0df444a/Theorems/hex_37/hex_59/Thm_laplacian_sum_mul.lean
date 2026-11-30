-- Prove2me | Theorems.hex_37.hex_59.Thm_laplacian_sum_mul
-- name    : laplacian_sum_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:32:16.710723+00:00
-- url     : https://prove2.me/theorems/37592907-fdea-5d96-b693-9ff943f5ace3
-- title:
--   laplacian sum mul: laplacian sum mul
-- statement:
--   The laplacian sum mul construction uses the laplacian sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1737-L1756
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1737-L1756

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem laplacian_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → ℂ → ℝ) {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) :
    Laplacian.laplacian (fun x => ∑ i ∈ s, c i * f i x) z =
      ∑ i ∈ s, c i * Laplacian.laplacian (f i) z := by sorry
