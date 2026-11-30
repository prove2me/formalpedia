-- Prove2me | solution 1 for BookProof.ClosureUniqueness.adjGraph_eq_of_isCoreOf
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:18:10.133127+00:00
-- url     : https://prove2.me/submissions/14fdf848-0f66-411f-b9af-990bb521c299

-- Generated from ChapterClosureUniqueness.lean — solution of BookProof.ClosureUniqueness.adjGraph_eq_of_isCoreOf
import Mathlib
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Theorems.hex_f9.hex_98.Thm_BookProof_ClosureUniqueness_clGraph_eq_of_isCoreOf
import Theorems.hex_f3.hex_a7.Thm_BookProof_ClosureUniqueness_adjGraph_eq_of_clGraph_eq
open BookProof.ClosureUniqueness




open BookProof.FarisLavine BookProof.EsaClosure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D D₁ D₂ Dom Dom₁ Dom₂ : Submodule ℂ F}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D D₁ D₂ Dom Dom₁ Dom₂ : Submodule ℂ F}

set_option maxHeartbeats 1000000 in
theorem solution {T₁ : D₁ →ₗ[ℂ] F} {T₂ : D₂ →ₗ[ℂ] F} (h : IsCoreOf T₁ T₂) :
    adjGraph T₁ = adjGraph T₂ := adjGraph_eq_of_clGraph_eq (clGraph_eq_of_isCoreOf h)
