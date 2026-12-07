-- Prove2me | solution 2 for BookProof.FarisLavine.mulSymbolOp_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:07.762286+00:00
-- url     : https://prove2.me/submissions/3d09bf59-7c57-4556-a7e2-1b7aa67a14b8

-- Generated from ChapterFarisLavine.lean — theorem BookProof.FarisLavine.mulSymbolOp_coe
import Mathlib
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f6.hex_76.Def_ChapterNavierStokesFarisLavineLift
open BookProof.FarisLavine




variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}




open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat




open scoped ENNReal
theorem solution (lam s : ℕ → ℝ) (hs : ∀ n, |s n| ≤ |lam n|)
    (f : mulSymbolDomain lam) :
    ((mulSymbolOp lam s hs f : L2Nat) : ℕ → ℂ) = mulSymbolFun s ((f : L2Nat) : ℕ → ℂ) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
