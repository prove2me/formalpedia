-- Prove2me | Theorems.hex_45.hex_4f.Thm_ExoticMean_Counterexample_exists_local_control_from_mean
-- name    : ExoticMean.Counterexample.exists_local_control_from_mean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:20:01.622011+00:00
-- url     : https://prove2.me/theorems/454f5934-4304-5af1-b497-32a0e253174d
-- title:
--   Counterexample: exists local control from mean
-- statement:
--   Steps 1–2 of the proof of Proposition 3.3: from a positive, normalized,
--   translation-invariant mean `m`, the maps `Φ_t u = J(1_{(0,t]} u)` satisfy the bound
--   `|Φ_t u| ≤ t ‖u‖`, `Φ_t 1 = t`, the composition property with `T = Id`, and recover `m`
--   on periodic indicators.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L163-L256
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Examples/NoRepresentation.lean#L163-L256

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Definitions.hex_41.hex_15.Def_ALCS_Examples_NoRepresentation
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open ExoticMean ExoticMean.Counterexample
attribute [local instance] ExoticMean.Counterexample._p2m_local_instance_df173129e1_47
open Periodization

theorem ExoticMean.Counterexample.exists_local_control_from_mean
    (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (h1 : m one = 1) (hT : ∀ a f, m (translate a f) = m f) :
    Nonempty (LocalControlData m) := by sorry
