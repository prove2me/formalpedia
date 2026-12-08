-- Prove2me | solution 3 for BookProof.StoneBridge.unboundedSelfAdjointOf_op
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:52:52.016636+00:00
-- url     : https://prove2.me/submissions/83b86a88-c31d-460c-b766-7671e2e01785

-- Generated from ChapterStoneBridge.lean — theorem BookProof.StoneBridge.unboundedSelfAdjointOf_op
import Mathlib
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_1b.hex_b6.Def_ChapterSirkBandLedger
open BookProof.StoneBridge






open Filter Topology
open scoped InnerProductSpace


open BookProof.FarisLavine BookProof.EsaClosure BookProof.YangMillsFriedrichs
open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution {D Dom : Submodule ℂ F} {Hc : D →ₗ[ℂ] F}
    {A : Dom →ₗ[ℂ] F} (hdense : Dense ((D : Submodule ℂ F) : Set F))
    (h : IsSelfAdjointExtension Hc A) :
    (unboundedSelfAdjointOf hdense h).op = A := by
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
  | (try unfold unboundedSelfAdjointOf; first | rfl | ring | abel | norm_num | simp_all | grind)
