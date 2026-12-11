-- Prove2me | Theorems.hex_47.hex_cd.Thm_Mata2024_Bridges_canonicalForecastAgreement
-- name    : Mata2024.Bridges.canonicalForecastAgreement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:27.918965+00:00
-- url     : https://prove2.me/theorems/47cd2e68-f9f1-5e08-b711-d2bb388378b0
-- title:
--   Observable forecast and canonical piecewise cash agree
-- statement:
--   Observable forecast and canonical piecewise cash agree. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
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
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.canonicalForecastAgreement (x : ℝ) (N : ℕ) (Y W : ℕ → ℝ≥0 → ℝ)
    (b b' J J' : ℕ → ℝ) (d d' : ℕ → ℝ≥0) (u u' : ℝ≥0)
    (hJ : ∀ j < N,J j = J' j) (hb : ∀ j ≤ N,b j = b' j)
    (hd : ∀ j < N,d j = d' j ∧ 0 < d j) (hu : u = u')
    (hY : ∀ j < N,Y j 0 = 0 ∧ IsCadlag (Y j) ∧
      (0 < b j ∨ b j = 0 ∧ LocallyBoundedVariationOn (Y j) univ))
    (hW : ∀ j < N,∀ s < d j,Y j s = W j s)
    (hWn : ∀ s ≤ u,Y N s = W N s) :
    let C₁ (p : ℝ≥0→ℝ) (a z : ℝ) (s : ℝ≥0) :=
      if 0 < a then Lst (fun t => if t < 0 then 0 else z+p t.toNNReal) a (s : ℝ)
      else (variationOnFromTo p univ 0 s+p s)/2+max z 0
    let C₂ (p : ℝ≥0→ℝ) (a z : ℝ) (s : ℝ≥0) :=
      if 0 < a then Rst (fun t => if t < 0 then 0 else z+p t.toNNReal) a (s : ℝ)
      else (variationOnFromTo p univ 0 s-p s)/2+max (-z) 0
    let l (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₁ (Y j) (b j) z s.toNNReal) (d j : ℝ)
    let r (j : ℕ) (z : ℝ) := leftLim (fun s : ℝ => C₂ (Y j) (b j) z s.toNNReal) (d j : ℝ)
    let q (j k : ℕ) := (((d' j : ℝ)-(1:ℝ)/((k : ℝ)+1)).toNNReal)
    let l' (j : ℕ) (z : ℝ) := if d' j = 0 then 0 else
      limUnder atTop (fun k => C₁ (W j) (b' j) z (q j k))
    let r' (j : ℕ) (z : ℝ) := if d' j = 0 then 0 else
      limUnder atTop (fun k => C₂ (W j) (b' j) z (q j k))
    let z : ℕ → ℝ := Nat.rec x (fun j y => y+J j-l j y+r j y)
    let z' : ℕ → ℝ := Nat.rec x (fun j y => y+J' j-l' j y+r' j y)
    ((∑ j ∈ Finset.range N,l j (z j))+C₁ (Y N) (b N) (z N) u =
      (∑ j ∈ Finset.range N,l' j (z' j))+C₁ (W N) (b' N) (z' N) u') ∧
    ((∑ j ∈ Finset.range N,r j (z j))+C₂ (Y N) (b N) (z N) u =
      (∑ j ∈ Finset.range N,r' j (z' j))+C₂ (W N) (b' N) (z' N) u') := by sorry
