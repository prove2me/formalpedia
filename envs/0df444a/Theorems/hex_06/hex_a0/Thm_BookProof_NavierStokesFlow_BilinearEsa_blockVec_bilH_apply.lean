-- Prove2me | Theorems.hex_06.hex_a0.Thm_BookProof_NavierStokesFlow_BilinearEsa_blockVec_bilH_apply
-- name    : BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH_apply
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:57:38.670733+00:00
-- url     : https://prove2.me/theorems/06a0f8cb-e138-4378-b334-4914edd46699
-- title:
--   `BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH_apply` (κ : J → ℝ) (x : lpFiniteModes (ℕ × J)) (j : J) (n : ℕ) : ((bilH κ x : L2I (ℕ × J)) : ℕ × J → ℂ) (n, j) = hFun...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesBilinearEsa`.
--
--   `BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH_apply` (κ : J → ℝ) (x : lpFiniteModes (ℕ × J)) (j : J) (n : ℕ) : ((bilH κ x : L2I (ℕ × J)) : ℕ × J → ℂ) (n, j) = hFun (κ j) (fun m => ((x : L2I (ℕ × J)) : ℕ × J → ℂ) (m, j)) n
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH_apply`.

-- Generated from ChapterNavierStokesBilinearEsa.lean — theorem BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH_apply
import Mathlib
import Definitions.hex_3d.hex_01.Def_ChapterNavierStokesBilinearEsa
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.BilinearEsa


open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine

variable {J : Type*}

theorem BookProof.NavierStokesFlow.BilinearEsa.blockVec_bilH_apply (κ : J → ℝ) (x : lpFiniteModes (ℕ × J)) (j : J) (n : ℕ) :
    ((bilH κ x : L2I (ℕ × J)) : ℕ × J → ℂ) (n, j)
      = hFun (κ j) (fun m => ((x : L2I (ℕ × J)) : ℕ × J → ℂ) (m, j)) n := by sorry
