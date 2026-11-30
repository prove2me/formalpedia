-- Prove2me | Theorems.hex_42.hex_8d.Thm_BookProof_FriedrichsCanonical_friedrichs_unique_selfAdjoint
-- name    : BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:38:33.656447+00:00
-- url     : https://prove2.me/theorems/428da1fd-37a6-4514-8982-eb15598bc824
-- title:
--   `BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint` (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) {Dom' : Submodule ℂ F} (A' : Dom' →ₗ[ℂ] F) (hA' : IsPositiveSelfAdjo
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint` (P : PosSymOp F) (hdense : Dense (P.dom : Set F)) {Dom' : Submodule ℂ F} (A' : Dom' →ₗ[ℂ] F) (hA' : IsPositiveSelfAdjointExtension P.op A') (hform : Dom' ≤ formDomain P) : Dom' = friedrichsDomain P ∧ ∀ (x : F) (hx : x ∈ Dom') (hx' : x ∈ friedrichsDomain P), A' ⟨x, hx⟩ = friedrichsOp P hdense ⟨x, hx'⟩
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint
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

theorem BookProof.FriedrichsCanonical.friedrichs_unique_selfAdjoint (P : PosSymOp F) (hdense : Dense (P.dom : Set F))
    {Dom' : Submodule ℂ F} (A' : Dom' →ₗ[ℂ] F)
    (hA' : IsPositiveSelfAdjointExtension P.op A') (hform : Dom' ≤ formDomain P) :
    Dom' = friedrichsDomain P ∧
      ∀ (x : F) (hx : x ∈ Dom') (hx' : x ∈ friedrichsDomain P),
        A' ⟨x, hx⟩ = friedrichsOp P hdense ⟨x, hx'⟩ := by sorry
