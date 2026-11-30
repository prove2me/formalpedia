-- Prove2me | solution 1 for ColomboGeneralK2.finsetADMSRhs_marked_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:25:08.271505+00:00
-- url     : https://prove2.me/submissions/893a5f9a-374e-43c1-8583-e5236d0adc0a

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_70.hex_7e.Thm_ColomboGeneralK2_selectedPairDetFinset_owner_laplace
import Theorems.hex_d1.hex_37.Thm_ColomboGeneralK2_marked_powersetCard_sum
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
      ∑ t ∈ U, ∑ rest ∈ (U.erase t).powersetCard n,
        w t * (∏ r ∈ rest, w r) *
          (∑ k : Fin (2 * n + 1),
            (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
              selectedPairDetFinset (eraseFirstPartnerRows Z k) rest) := by
  let F : I → Finset I → R := fun t rest ↦
    w t * (∏ r ∈ rest, w r) *
      (∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pairWedge Z t 0 (Fin.succ k) *
          selectedPairDetFinset (eraseFirstPartnerRows Z k) rest)
  calc
    finsetADMSRhs (n + 1) Z w U =
        ∑ S ∈ U.powersetCard (n + 1), ∑ t ∈ S, F t (S.erase t) := by
      simp only [finsetADMSRhs]
      apply Finset.sum_congr rfl
      intro S hS
      have hs : S.card = n + 1 := (Finset.mem_powersetCard.mp hS).2
      rw [selectedPairDetFinset_owner_laplace Z S hs]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp only [F]
      rw [← Finset.mul_prod_erase S w ht]
    _ = ∑ t ∈ U, ∑ rest ∈ (U.erase t).powersetCard n, F t rest :=
      marked_powersetCard_sum U n F
    _ = _ := by rfl
end ColomboGeneralK2
