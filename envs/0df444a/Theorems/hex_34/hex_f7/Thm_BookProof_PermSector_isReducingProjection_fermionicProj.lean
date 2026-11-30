-- Prove2me | Theorems.hex_34.hex_f7.Thm_BookProof_PermSector_isReducingProjection_fermionicProj
-- name    : BookProof.PermSector.isReducingProjection_fermionicProj
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:44:48.732977+00:00
-- url     : https://prove2.me/theorems/34f779b6-ffac-43c8-a3bf-f332c8534750
-- title:
--   `BookProof.PermSector.isReducingProjection_fermionicProj` (n : ℕ) : IsReducingProjection (fermionicProj Hs n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.isReducingProjection_fermionicProj` (n : ℕ) : IsReducingProjection (fermionicProj Hs n)
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.isReducingProjection_fermionicProj`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.isReducingProjection_fermionicProj
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.isReducingProjection_fermionicProj (n : ℕ) :
    IsReducingProjection (fermionicProj Hs n) := by sorry
