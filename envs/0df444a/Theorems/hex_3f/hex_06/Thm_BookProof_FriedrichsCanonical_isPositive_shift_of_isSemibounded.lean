-- Prove2me | Theorems.hex_3f.hex_06.Thm_BookProof_FriedrichsCanonical_isPositive_shift_of_isSemibounded
-- name    : BookProof.FriedrichsCanonical.isPositive_shift_of_isSemibounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:38:30.723978+00:00
-- url     : https://prove2.me/theorems/3f06d92a-0f81-4b5b-ab95-867ef0ca03de
-- title:
--   `BookProof.FriedrichsCanonical.isPositive_shift_of_isSemibounded` {Dom : Submodule ℂ F} (H : D →ₗ[ℂ] F) (c : ℝ) (A : Dom →ₗ[ℂ] F) (hA : IsSemiboundedSelfAdjointExtension c H A) : I
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.isPositive_shift_of_isSemibounded` {Dom : Submodule ℂ F} (H : D →ₗ[ℂ] F) (c : ℝ) (A : Dom →ₗ[ℂ] F) (hA : IsSemiboundedSelfAdjointExtension c H A) : IsPositiveSelfAdjointExtension (H + (c : ℂ) • D.subtype) (A + (c : ℂ) • Dom.subtype)
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.isPositive_shift_of_isSemibounded`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.isPositive_shift_of_isSemibounded
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.YangMillsFriedrichs
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {D : Submodule ℂ F}

theorem BookProof.FriedrichsCanonical.isPositive_shift_of_isSemibounded {Dom : Submodule ℂ F} (H : D →ₗ[ℂ] F) (c : ℝ)
    (A : Dom →ₗ[ℂ] F) (hA : IsSemiboundedSelfAdjointExtension c H A) :
    IsPositiveSelfAdjointExtension (H + (c : ℂ) • D.subtype) (A + (c : ℂ) • Dom.subtype) := by sorry
