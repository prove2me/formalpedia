-- Prove2me | Theorems.hex_36.hex_9f.Thm_BookProof_FriedrichsExtension_unbounded_friedrichs_example
-- name    : BookProof.FriedrichsExtension.unbounded_friedrichs_example
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-03T13:15:35.613874+00:00
-- url     : https://prove2.me/theorems/369face2-3b1a-47bf-9bc0-623bf5e414e8
-- title:
--   The Lean 4 theorem `unbounded_friedrichs_example` in the `ChapterFriedrichsExtension` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `unbounded_friedrichs_example` in the `ChapterFriedrichsExtension` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterFriedrichsExtension.lean

-- Generated from ChapterFriedrichsExtension.lean — theorem BookProof.FriedrichsExtension.unbounded_friedrichs_example
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.HermiteGalerkin
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsExtension

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable [CompleteSpace F]



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin
open scoped InnerProductSpace ENNReal lp

theorem BookProof.FriedrichsExtension.unbounded_friedrichs_example :
    (∃ (Dom : Submodule ℂ (ℓ²(ℕ, ℂ))) (A : Dom →ₗ[ℂ] ℓ²(ℕ, ℂ)),
        IsPositiveSelfAdjointExtension ell2ExampleMatrix A) ∧
      ∀ C : ℝ, ∃ x : finiteModeDomain ell2Basis,
        C * ‖(x : ℓ²(ℕ, ℂ))‖ < ‖ell2ExampleMatrix x‖ := by sorry
