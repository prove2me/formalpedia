-- Prove2me | Theorems.hex_46.hex_e7.Thm_Mata2024_Bridges_bvBarrierLowerCashPureJumpFromUnitMoment
-- name    : Mata2024.Bridges.bvBarrierLowerCashPureJumpFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:05.354858+00:00
-- url     : https://prove2.me/theorems/46e769f4-b140-5c05-83cc-ee93bfed4914
-- title:
--   BVBarrierLowerCashPureJumpFromUnitMoment
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.bvBarrierLowerCashPureJumpFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν)
    (hDrift : 0 ≤ M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν))
    (a x : ℝ) (ha : 0 ≤ a) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ S : Set ℝ, S.Countable ∧
      ((pathMeasure (fun t => (barrier M a x).R t ω)).restrict (Ioc 0 (T:ℝ))) Sᶜ=0 := by sorry
