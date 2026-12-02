-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.word_pair_tail_length_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:10:59.4149+00:00
-- url     : https://prove2.me/submissions/9f231f58-35cb-4840-8113-da00af52c4fe

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {b : Bool}
    (w : Monoid.CoprodI.Word (binaryFamily G H)) :
    (Monoid.CoprodI.Word.equivPair b w).tail.toList.length ≤ w.toList.length := by
  classical
  let p := Monoid.CoprodI.Word.equivPair b w
  have hrcons : Monoid.CoprodI.Word.rcons p = w := by
    rw [← Monoid.CoprodI.Word.equivPair_symm]
    exact (Monoid.CoprodI.Word.equivPair b).symm_apply_apply w
  change p.tail.toList.length ≤ w.toList.length
  by_cases hp : p.head = 1
  · rw [Monoid.CoprodI.Word.rcons, dif_pos hp] at hrcons
    simp [hrcons]
  · rw [Monoid.CoprodI.Word.rcons, dif_neg hp] at hrcons
    have hlen : w.toList.length = p.tail.toList.length + 1 := by
      calc
        w.toList.length =
            (Monoid.CoprodI.Word.cons p.head p.tail p.fstIdx_ne hp).toList.length := by
          rw [hrcons]
        _ = p.tail.toList.length + 1 := by
          simp [Monoid.CoprodI.Word.cons]
    omega
end MarshallHall.GeneralGrushko
