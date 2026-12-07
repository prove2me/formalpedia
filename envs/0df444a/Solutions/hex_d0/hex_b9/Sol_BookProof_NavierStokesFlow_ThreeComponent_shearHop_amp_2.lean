-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.shearHop_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:32.57124+00:00
-- url     : https://prove2.me/submissions/87f88a4c-26a5-445f-8d62-9ae0cc6a6c02

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.shearHop_amp
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i : Fin 3) : (shearHop A c i).amp = ampShear c i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
