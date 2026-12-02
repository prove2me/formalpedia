-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.card_verticalZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:34:27.425408+00:00
-- url     : https://prove2.me/submissions/b7f2798b-8194-42fd-8770-ae0f6acf6b6b

import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    Fintype.card { ω : Word n // VerticalZero ω } = Nat.choose (2 * n) n := by
  rw [Fintype.card_congr ((verticalZeroEquivEqualCardPairs n).trans
    (equalCardPairsEquivSigma n))]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin]
  calc
    (∑ k : Fin (n + 1), n.choose k.1 * n.choose k.1) =
        ∑ k ∈ Finset.range (n + 1), n.choose k * n.choose k :=
      Fin.sum_univ_eq_sum_range (fun k => n.choose k * n.choose k) (n + 1)
    _ = Nat.choose (2 * n) n := by simpa [pow_two] using Nat.sum_range_choose_sq n
end SquareMaximality.ClosedWalk
