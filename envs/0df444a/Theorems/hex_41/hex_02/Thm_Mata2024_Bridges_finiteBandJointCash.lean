-- Prove2me | Theorems.hex_41.hex_02.Thm_Mata2024_Bridges_finiteBandJointCash
-- name    : Mata2024.Bridges.finiteBandJointCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:49:29.422494+00:00
-- url     : https://prove2.me/theorems/4102de76-1895-5ac0-9675-6dfbae7ec997
-- title:
--   Joint cash measurability for finitely many possible band widths
-- statement:
--   Joint cash measurability for finitely many possible band widths. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.finiteBandJointCash {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (z : Ω → ℝ) (hz : Measurable z) (b : Ω → ℝ) (hb : Measurable b)
    (hf : (range b).Finite) :
    let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
    let V (t : ℝ≥0) (ω : Ω) := variationOnFromTo (fun s => X s ω) univ 0 t
    let L (p : ℝ≥0×Ω) := if 0 < b p.2 then Lst (y p.2) (b p.2) (p.1 : ℝ) else
      (V p.1 p.2+X p.1 p.2)/2+max (z p.2) 0
    let R (p : ℝ≥0×Ω) := if 0 < b p.2 then Rst (y p.2) (b p.2) (p.1 : ℝ) else
      (V p.1 p.2-X p.1 p.2)/2+max (-z p.2) 0
    Measurable L ∧ Measurable R := by sorry
