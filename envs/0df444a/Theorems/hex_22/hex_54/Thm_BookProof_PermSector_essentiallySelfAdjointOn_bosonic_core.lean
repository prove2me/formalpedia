-- Prove2me | Theorems.hex_22.hex_54.Thm_BookProof_PermSector_essentiallySelfAdjointOn_bosonic_core
-- name    : BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-09T17:24:11.464195+00:00
-- url     : https://prove2.me/theorems/2254caf9-72f9-4565-bbe4-5bcb75cac01d
-- title:
--   `BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core` (n : ℕ) (hcore : IsGraphCore D A) (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) : Essentia
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPermutationSectorEsa`.
--
--   `BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core` (n : ℕ) (hcore : IsGraphCore D A) (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) : EssentiallySelfAdjointOn (redDom (bosonicProj Hs n) (sectorCore Hs D₂ D n)) (redOp (restrictOp (sectorOp Hs D₂ A n) (sectorCore_le_sectorDom Hs D₂ D n)) (isReducingProjection_bosonicProj Hs n) ((permRep Hs n).commutes_avgProj (hD := permRep_mem_sectorCore Hs D₂ D n) (permRep_commutes_sectorCore Hs D₂ A D n)))
--
--   Formalization note: Lean 4 identifier `BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core`.

-- Generated from ChapterPermutationSectorEsa.lean — theorem BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Mathlib
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Theorems.hex_5e.hex_40.Thm_BookProof_PermSector_isReducingProjection_bosonicProj
import Theorems.hex_c1.hex_cc.Thm_BookProof_PermSector_permRep_mem_sectorCore
import Theorems.hex_14.hex_c5.Thm_BookProof_PermSector_permRep_commutes_sectorCore
import Theorems.hex_c7.hex_e0.Thm_BookProof_GroupAverage_UnitaryRep_commutes_avgProj
open BookProof.DirectSumEsa
open BookProof.GraphCore
open BookProof.TensorCore
open BookProof.PermSector



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore
open BookProof.TensorPerm

noncomputable section

variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  (D : Submodule ℂ Hs.carrier)

theorem BookProof.PermSector.essentiallySelfAdjointOn_bosonic_core (n : ℕ) (hcore : IsGraphCore D A)
    (hesa : EssentiallySelfAdjointOn (sectorDom Hs D₂ n) (sectorOp Hs D₂ A n)) :
    EssentiallySelfAdjointOn
      (redDom (bosonicProj Hs n) (sectorCore Hs D₂ D n))
      (redOp (restrictOp (sectorOp Hs D₂ A n) (sectorCore_le_sectorDom Hs D₂ D n))
        (isReducingProjection_bosonicProj Hs n)
        ((permRep Hs n).commutes_avgProj
          (hD := permRep_mem_sectorCore Hs D₂ D n)
          (permRep_commutes_sectorCore Hs D₂ A D n))) := by sorry
