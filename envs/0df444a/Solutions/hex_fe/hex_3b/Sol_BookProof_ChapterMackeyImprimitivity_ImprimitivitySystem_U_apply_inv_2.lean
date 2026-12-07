-- Prove2me | solution 2 for BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_apply_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:56.012815+00:00
-- url     : https://prove2.me/submissions/99e31858-6b80-471b-b708-8ab7e5fec7cc

-- Generated from ChapterMackeyImprimitivity.lean — theorem BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_apply_inv
import Mathlib
import Definitions.hex_95.hex_b0.Def_ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity


open scoped InnerProductSpace
open Finset


variable {G : Type*} [Group G] {X : Type*} [Fintype X] [MulAction G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (S : ImprimitivitySystem G X E)
theorem solution (g : G) (ψ : E) : S.U g (S.U g⁻¹ ψ) = ψ := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
