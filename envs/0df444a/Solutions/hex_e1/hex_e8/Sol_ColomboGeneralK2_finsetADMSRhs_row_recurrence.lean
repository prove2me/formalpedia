-- Prove2me | solution 1 for ColomboGeneralK2.finsetADMSRhs_row_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:04.774799+00:00
-- url     : https://prove2.me/submissions/71b18081-a86b-4dc1-b1ea-29b39425c938

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_e4.hex_4c.Thm_ColomboGeneralK2_finsetADMSRhs_marked_recurrence
import Theorems.hex_73.hex_1e.Thm_ColomboGeneralK2_contraction_expand_rhs
import Theorems.hex_d0.hex_2d.Thm_ColomboGeneralK2_rhs_contraction_erase
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol


attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (w : I → R) (U : Finset I) :
    finsetADMSRhs (n + 1) Z w U =
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pullbackFinset Z w U 0 (Fin.succ k) *
          finsetADMSRhs n (eraseFirstPartnerRows Z k) w U := by
  rw [finsetADMSRhs_marked_recurrence]
  calc
    _ = ∑ t ∈ U, w t *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            finsetADMSRhs n (eraseFirstPartnerRows Z k) w (U.erase t)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [contraction_expand_rhs]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro rest hrest
      ring
    _ = ∑ t ∈ U, w t *
        (∑ k : Fin (2 * n + 1),
          (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
            finsetADMSRhs n (eraseFirstPartnerRows Z k) w U) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [rhs_contraction_erase Z w U ht]
    _ = _ := by
      simp only [pullbackFinset]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      ring
end ColomboGeneralK2
