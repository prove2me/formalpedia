-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SecondQuant.fockOp_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:52:47.024633+00:00
-- url     : https://prove2.me/submissions/00a2db0c-5cad-4567-920f-926bd4d4d377

-- Generated from ChapterNavierStokesFockFarisLavine.lean — theorem BookProof.NavierStokesFlow.SecondQuant.fockOp_comp
import Mathlib
import Definitions.hex_ff.hex_05.Def_ChapterNavierStokesFockFarisLavine
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SecondQuant








open scoped ENNReal



open FarisLavineLift

variable {ι : Type*}
variable {S : ι → Type*} [∀ m, NormedAddCommGroup (S m)] [∀ m, InnerProductSpace ℂ (S m)]
variable {D : ∀ m, Submodule ℂ (S m)}
theorem solution (A B : ∀ m, D m →ₗ[ℂ] D m) :
    fockOp (fun m => (A m).comp (B m)) = (fockOp A).comp (fockOp B) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
