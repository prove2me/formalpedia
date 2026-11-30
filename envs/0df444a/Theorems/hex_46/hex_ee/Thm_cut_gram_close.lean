-- Prove2me | Theorems.hex_46.hex_ee.Thm_cut_gram_close
-- name    : cut_gram_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:18:01.58652+00:00
-- url     : https://prove2.me/theorems/46ee2b39-9239-5cb7-8d38-109fe1214887
-- title:
--   cut gram close: cut gram close
-- statement:
--   **Gram entries of cut-offs** differ from those of the original functions by `O(t)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L330-L441
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L330-L441

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem cut_gram_close {w v : ℂ → ℝ} (hw : DiskNice w) (hv : DiskNice v) {ρ : ℂ → ℝ}
    (hρ : ContinuousOn ρ (ball 0 1)) {B : ℝ} (hB : ∀ z ∈ ball (0 : ℂ) 1, |ρ z| ≤ B) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ 1 / 2 →
      |(∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ (fun x => cutB t x * w x) z)
          (fderiv ℝ (fun x => cutB t x * v x) z)) -
        ∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ w z) (fderiv ℝ v z)| ≤ K * t ∧
      |(∫ z in ball (0 : ℂ) 1, ρ z * (cutB t z * w z) * (cutB t z * v z)) -
        ∫ z in ball (0 : ℂ) 1, ρ z * w z * v z| ≤ K * t := by sorry
