-- Prove2me | Theorems.hex_0d.hex_07.Thm_BookProof_DirectSumEsa_fockH_stone_flow
-- name    : BookProof.DirectSumEsa.fockH_stone_flow
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T23:00:50.016348+00:00
-- url     : https://prove2.me/theorems/0d07acdf-9a30-4029-8115-bea65d10fbbb
-- title:
--   `BookProof.DirectSumEsa.fockH_stone_flow` {w : ℝ → ℝ} (hw : Measurable w) : ∃ (T : ChapterStoneResolvent.UnboundedSelfAdjoint fockSpace) (U : ℝ → (fockSpace →L[ℂ] fockSpace)), EsaC
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDirectSumEsa`.
--
--   `BookProof.DirectSumEsa.fockH_stone_flow` {w : ℝ → ℝ} (hw : Measurable w) : ∃ (T : ChapterStoneResolvent.UnboundedSelfAdjoint fockSpace) (U : ℝ → (fockSpace →L[ℂ] fockSpace)), EsaClosure.IsSelfAdjointExtension ((fockCore w).subtype.comp (fockH hw)) T.op ∧ StoneBridge.IsStoneFlow T U
--
--   Formalization note: Lean 4 identifier `BookProof.DirectSumEsa.fockH_stone_flow`.

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.fockH_stone_flow
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.EsaClosure
open BookProof.ChapterLinftyMultiplication
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.StoneBridge
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem BookProof.DirectSumEsa.fockH_stone_flow {w : ℝ → ℝ} (hw : Measurable w) :
    ∃ (T : ChapterStoneResolvent.UnboundedSelfAdjoint fockSpace)
      (U : ℝ → (fockSpace →L[ℂ] fockSpace)),
      EsaClosure.IsSelfAdjointExtension ((fockCore w).subtype.comp (fockH hw)) T.op ∧
        StoneBridge.IsStoneFlow T U := by sorry
