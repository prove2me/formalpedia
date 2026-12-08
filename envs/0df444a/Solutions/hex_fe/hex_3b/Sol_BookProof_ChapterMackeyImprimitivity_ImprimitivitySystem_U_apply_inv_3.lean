-- Prove2me | solution 3 for BookProof.ChapterMackeyImprimitivity.ImprimitivitySystem.U_apply_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:45:48.942489+00:00
-- url     : https://prove2.me/submissions/0288efcf-ff01-4ccd-a5cd-61efdce46f34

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold S.U; first | rfl | ring | abel | norm_num | simp_all | grind)
