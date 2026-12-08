-- Prove2me | solution 2 for BookProof.NavierStokesFlow.FockOfFock.coeffOp_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:04:39.190972+00:00
-- url     : https://prove2.me/submissions/00d0d1ff-42b8-44cd-a5be-a55b5d4b27f8

-- Generated from ChapterNavierStokesFockSpace.lean — theorem BookProof.NavierStokesFlow.FockOfFock.coeffOp_coe
import Mathlib
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock








open FullEsa



variable {ι : Type*}
theorem solution (T : (ι → ℂ) → ι → ℂ) (hsupp) (hadd) (hsmul) (f : lpFiniteModes ι) :
    (((coeffOp T hsupp hadd hsmul f : lpFiniteModes ι) : lp (fun _ : ι => ℂ) 2) : ι → ℂ)
      = T ((f : lp (fun _ : ι => ℂ) 2) : ι → ℂ) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
