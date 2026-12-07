-- Prove2me | solution 2 for BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:39:06.40673+00:00
-- url     : https://prove2.me/submissions/d8bfa85f-894d-4f97-83d7-53747b894b97

-- Generated from ChapterNavierStokesBilinearEsa.lean — theorem BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH
import Mathlib
import Definitions.hex_3d.hex_01.Def_ChapterNavierStokesBilinearEsa
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Theorems.hex_43.hex_57.Thm_BookProof_NavierStokesFlow_BilinearEsa_blockVec_mem_maxDom
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.BilinearEsa


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine

variable {J : Type*}
theorem solution (κ : J → ℝ) (hκ : ∀ j, 0 ≤ κ j) (v : lpFiniteModes (ℕ × J)) (j : J) :
    blockVec ((bilH κ v : L2I (ℕ × J))) j
      = nsH (κ j) (hκ j) ⟨blockVec ((v : L2I (ℕ × J))) j, blockVec_mem_maxDom κ v j⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
