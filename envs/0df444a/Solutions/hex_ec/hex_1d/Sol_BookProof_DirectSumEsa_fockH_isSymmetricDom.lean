-- Prove2me | solution 1 for BookProof.DirectSumEsa.fockH_isSymmetricDom
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T06:11:58.354453+00:00
-- url     : https://prove2.me/submissions/a23ab735-cf33-4589-a97f-322a2ed60464

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.fockH_isSymmetricDom
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Theorems.hex_13.hex_25.Thm_BookProof_DirectSumEsa_dsOpD_isSymmetricDom
import Theorems.hex_30.hex_34.Thm_BookProof_NavierStokesFlow_FockContinuum_multOp_isSymmetricDom
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_8c.hex_4d.Def_ChapterLinftyMultiplication
import Definitions.hex_89.hex_2a.Def_ChapterNavierStokesFockContinuum
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Theorems.hex_19.hex_27.Thm_BookProof_NavierStokesFlow_FullEsa_IsSymmetricDom_sub
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
open BookProof.ChapterLinftyMultiplication
open BookProof.NavierStokesFlow.FockContinuum
open BookProof.NavierStokesFlow.FullEsa
open BookProof.NavierStokesFlow.FullEsa.NSFullData
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open BookProof.DirectSumEsa in
theorem solution {w : ℝ → ℝ} (hw : Measurable w) :
    IsSymmetricDom (fockH hw) := by
  exact BookProof.DirectSumEsa.dsOpD_isSymmetricDom _ (fun n => BookProof.NavierStokesFlow.FockContinuum.multOp_isSymmetricDom _ _)
