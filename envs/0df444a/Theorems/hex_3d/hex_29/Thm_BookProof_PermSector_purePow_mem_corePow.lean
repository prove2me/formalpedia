-- Prove2me | Theorems.hex_3d.hex_29.Thm_BookProof_PermSector_purePow_mem_corePow
-- name    : BookProof.PermSector.purePow_mem_corePow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T17:07:51.639991+00:00
-- url     : https://prove2.me/theorems/3d29d822-e1ec-4aa3-9d36-bdf6a4f4b4fd
-- title:
--   `BookProof.PermSector.purePow_mem_corePow` : ∀ (n : ℕ) (f : Fin n → D₂), (∀ i, ((f i : Hs.carrier)) ∈ D) → purePow (domSpace Hs D₂) n f ∈ corePow Hs D₂ D n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.purePow_mem_corePow` : ∀ (n : ℕ) (f : Fin n → D₂), (∀ i, ((f i : Hs.carrier)) ∈ D) → purePow (domSpace Hs D₂) n f ∈ corePow Hs D₂ D n
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.purePow_mem_corePow`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.purePow_mem_corePow
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.GroupAverage BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.purePow_mem_corePow : ∀ (n : ℕ) (f : Fin n → D₂),
    (∀ i, ((f i : Hs.carrier)) ∈ D) →
      purePow (domSpace Hs D₂) n f ∈ corePow Hs D₂ D n := by sorry
