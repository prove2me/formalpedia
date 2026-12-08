-- Prove2me | solution 3 for BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:20.312392+00:00
-- url     : https://prove2.me/submissions/a314556f-c95c-4e89-a515-939f75511efb

-- Generated from ChapterMackeyImprimitivity.lean — theorem BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_inv_apply
import Mathlib
import Definitions.hex_95.hex_b0.Def_ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity
open BookProof.ChapterMackeyImprimitivity


open scoped InnerProductSpace
open Finset


variable {G : Type*} [Group G] {X : Type*} [Fintype X] [MulAction G X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (S : ImprimitivitySystem G X E)
theorem solution (g : G) (ψ : E) : S.U g⁻¹ (S.U g ψ) = ψ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold S.U; first | rfl | simp_all | ring | omega | grind | aesop)
