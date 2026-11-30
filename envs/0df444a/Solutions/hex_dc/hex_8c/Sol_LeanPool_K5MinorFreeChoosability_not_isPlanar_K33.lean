-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.not_isPlanar_K33
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:30:12.566056+00:00
-- url     : https://prove2.me/submissions/a5c3f457-2bf6-483f-840a-72e6b16eb40d

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_04.hex_12.Thm_LeanPool_K5MinorFreeChoosability_card_neighbor_le_card_sameCycle
public import Theorems.hex_60.hex_b6.Thm_LeanPool_K5MinorFreeChoosability_four_le_card_face
public import Theorems.hex_32.hex_70.Thm_LeanPool_K5MinorFreeChoosability_one_le_numComponents
public import Theorems.hex_9f.hex_75.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_SameBranch_trans
public import Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans
public import Theorems.hex_60.hex_68.Thm_LeanPool_K5MinorFreeChoosability_card_dart_eq_two_mul
public import Theorems.hex_f0.hex_fd.Thm_LeanPool_K5MinorFreeChoosability_mul_numClasses_le


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution : ¬ IsPlanar K33 := by
  rintro ⟨P⟩
  have h0 := P.eulerDefect_eq_zero
  have hn : Nat.card K33.Dart = 18 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdeg : ∀ v, 3 ≤ Nat.card {u // K33.Adj v u} := by
    intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  have hside : ∀ u v, K33.Adj u v → u.isLeft ≠ v.isLeft := by decide
  have hα := card_dart_eq_two_mul K33
  have hσ : 3 * cycleCount P.rot ≤ Nat.card K33.Dart :=
    mul_numClasses_le _ 3 fun d =>
      (hdeg d.fst).trans (card_neighbor_le_card_sameCycle P.isRotationSystem d)
  have hφ : 4 * cycleCount (P.rot * dartSymm _) ≤ Nat.card K33.Dart :=
    mul_numClasses_le _ 4 fun d =>
      four_le_card_face P.isRotationSystem (fun v => le_trans (by norm_num) (hdeg v)) _
        hside d
  have hne : Nonempty K33.Dart := ⟨⟨(Sum.inl 0, Sum.inr 0), by decide⟩⟩
  have hK := one_le_numComponents P.rot (dartSymm K33)
  unfold eulerDefect at h0
  omega
end LeanPool.K5MinorFreeChoosability
