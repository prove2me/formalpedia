-- Prove2me | Theorems.hex_22.hex_20.Thm_BookProof_FockFieldPerturbation_fieldVec_unbounded
-- name    : BookProof.FockFieldPerturbation.fieldVec_unbounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:36:17.757289+00:00
-- url     : https://prove2.me/theorems/2220e2d3-d2a5-40b8-9b4d-7a9574574916
-- title:
--   `BookProof.FockFieldPerturbation.fieldVec_unbounded` (k : ℕ) (C : ℝ) : ∃ u : FockAlg, ‖toLp u‖ = 1 ∧ C ≤ ‖toLp (fieldVec (Finsupp.single k 1) u)‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockFieldPerturbation`.
--
--   `BookProof.FockFieldPerturbation.fieldVec_unbounded` (k : ℕ) (C : ℝ) : ∃ u : FockAlg, ‖toLp u‖ = 1 ∧ C ≤ ‖toLp (fieldVec (Finsupp.single k 1) u)‖
--
--   Formalization note: Lean 4 identifier `BookProof.FockFieldPerturbation.fieldVec_unbounded`.

-- Generated from ChapterFockFieldPerturbation.lean — theorem BookProof.FockFieldPerturbation.fieldVec_unbounded
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Mathlib
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.FockFieldPerturbation


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability

theorem BookProof.FockFieldPerturbation.fieldVec_unbounded (k : ℕ) (C : ℝ) :
    ∃ u : FockAlg, ‖toLp u‖ = 1 ∧ C ≤ ‖toLp (fieldVec (Finsupp.single k 1) u)‖ := by sorry
