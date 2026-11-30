-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.pIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:03:36.604537+00:00
-- url     : https://prove2.me/submissions/a128d1c3-3de1-4178-ba80-6476bb05acbc

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
import Theorems.hex_7e.hex_a9.Thm_PositivityTheory_KB_AffineStabilizerVanishing_permU_coe
import Theorems.hex_db.hex_09.Thm_PositivityTheory_KB_AffineStabilizerVanishing_permU_inv_coe
import Theorems.hex_40.hex_44.Thm_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff
import Theorems.hex_74.hex_6f.Thm_PositivityTheory_KB_AffineStabilizerVanishing_one_not_mem_span
import Theorems.hex_4f.hex_b3.Thm_PositivityTheory_KB_AffineStabilizerVanishing_finite_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution : PIndex := by
  intro L _ _ N π hπ
  have hfin := finite_cosets N π hπ
  refine ⟨hfin, ?_⟩
  rw [Subgroup.index, ← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
  rcases N with _ | N
  · exact Nat.zero_le _
  let g : Fin (N + 1) → Quotient (QuotientGroup.rightRel (Gq (toK L (N + 1)) (qel L (N + 1) π hπ.ne_zero))) :=
    fun j => Quotient.mk _ (permU (Equiv.swap 0 j))
  have hg : Function.Injective g := by
    intro j k hjk
    by_contra hne
    have h := QuotientGroup.rightRel_apply.1 (Quotient.exact hjk)
    rw [mem_Gq_iff] at h
    have hk0 : ((Equiv.swap 0 k) j : ℕ) ≠ 0 := by
      intro h0
      have : (Equiv.swap 0 k) j = 0 := Fin.ext h0
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at this
      exact hne this
    have := h ((Equiv.swap 0 k) j) 0 rfl hk0
    rw [Units.val_mul, permU_coe, permU_inv_coe, permMatrix_mul_apply, if_pos] at this
    · exact one_not_mem_span hπ this
    · simp [Equiv.swap_apply_self]
  have := Nat.card_le_card_of_injective g hg
  simpa using this
end PositivityTheory.KB.AffineStabilizerVanishing
