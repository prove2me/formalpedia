-- Prove2me | Theorems.hex_03.hex_bd.Thm_Mata2024_Bridges_canonicalLegCashLeftPrefixAgreement
-- name    : Mata2024.Bridges.canonicalLegCashLeftPrefixAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:33.371219+00:00
-- url     : https://prove2.me/theorems/03bd9cd4-383a-518c-a76e-fe1d5514e1d3
-- title:
--   Canonical regulator left limits are determined by prior segment data
-- statement:
--   Canonical regulator left limits are determined by prior segment data. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalLegCashLeftPrefixAgreement (Y Z : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (b x : ℝ) (hb : 0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ)
    (d : ℝ≥0) (hd : 0 < d) (h : ∀ s < d,Y s = Z s) :
    let C₁ (W : ℝ≥0 → ℝ) (t : ℝ≥0) :=
      if 0 < b then Lst (fun s => if s < 0 then 0 else x+W s.toNNReal) b (t : ℝ)
      else (variationOnFromTo W univ 0 t+W t)/2+max x 0
    let C₂ (W : ℝ≥0 → ℝ) (t : ℝ≥0) :=
      if 0 < b then Rst (fun s => if s < 0 then 0 else x+W s.toNNReal) b (t : ℝ)
      else (variationOnFromTo W univ 0 t-W t)/2+max (-x) 0
    let q (j : ℕ) := (((d : ℝ)-(1:ℝ)/((j : ℝ)+1)).toNNReal)
    (limUnder atTop (fun j => C₁ Z (q j)) = leftLim (fun s : ℝ => C₁ Y s.toNNReal) (d : ℝ)) ∧
    (limUnder atTop (fun j => C₂ Z (q j)) = leftLim (fun s : ℝ => C₂ Y s.toNNReal) (d : ℝ)) := by sorry
