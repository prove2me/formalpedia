-- Prove2me | Theorems.hex_0f.hex_12.Thm_BookProof_PermSector_permOp_two_eq_swapH
-- name    : BookProof.PermSector.permOp_two_eq_swapH
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T09:51:21.083976+00:00
-- url     : https://prove2.me/theorems/0f12c9e3-f582-42dc-a2db-798aa9a0348a
-- title:
--   `BookProof.PermSector.permOp_two_eq_swapH` (x : (Hs.pow 2).carrier) : permOp Hs 2 (Equiv.swap 0 1) x = BookProof.TwoParticleSector.swapH Hs x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.permOp_two_eq_swapH` (x : (Hs.pow 2).carrier) : permOp Hs 2 (Equiv.swap 0 1) x = BookProof.TwoParticleSector.swapH Hs x
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.permOp_two_eq_swapH`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.permOp_two_eq_swapH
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

theorem BookProof.PermSector.permOp_two_eq_swapH (x : (Hs.pow 2).carrier) :
    permOp Hs 2 (Equiv.swap 0 1) x = BookProof.TwoParticleSector.swapH Hs x := by sorry
