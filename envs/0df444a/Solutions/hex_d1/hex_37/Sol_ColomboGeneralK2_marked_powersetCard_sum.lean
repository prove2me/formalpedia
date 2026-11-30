-- Prove2me | solution 1 for ColomboGeneralK2.marked_powersetCard_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:20.198485+00:00
-- url     : https://prove2.me/submissions/1eab1d6c-00d1-407a-8b20-86f413601530

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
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
theorem _root_.solution {A : Type*} [AddCommMonoid A]
    (U : Finset I) (n : Nat) (F : I → Finset I → A) :
    (∑ chosen ∈ U.powersetCard (n + 1),
      ∑ t ∈ chosen, F t (chosen.erase t)) =
    ∑ t ∈ U, ∑ rest ∈ (U.erase t).powersetCard n, F t rest := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
      (fun marked _ ↦ ⟨marked.2, marked.1.erase marked.2⟩)
      (fun marked _ ↦ ⟨insert marked.1 marked.2, marked.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨chosen, t⟩ hr
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hr ⊢
    rcases hr with ⟨⟨hsub, hcard⟩, ht⟩
    refine ⟨hsub ht, ?_⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, hsub (Finset.mem_erase.mp hx).2⟩
    · rw [Finset.card_erase_of_mem ht, hcard]
      omega
  · intro ⟨t, rest⟩ hr
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hr ⊢
    rcases hr with ⟨htU, hsub, hcard⟩
    have htRest : t ∉ rest := by
      intro ht
      exact (Finset.mem_erase.mp (hsub ht)).1 rfl
    refine ⟨?_, Finset.mem_insert_self t rest⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with (rfl | hx)
      · exact htU
      · exact (Finset.mem_erase.mp (hsub hx)).2
    · rw [Finset.card_insert_of_notMem htRest, hcard]
  · intro ⟨chosen, t⟩ hr
    simp only [Finset.mem_sigma] at hr
    simp [Finset.insert_erase hr.2]
  · intro ⟨t, rest⟩ hr
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hr
    have htRest : t ∉ rest := by
      intro ht
      exact (Finset.mem_erase.mp (hr.2.1 ht)).1 rfl
    simp [htRest]
  · intro ⟨chosen, t⟩ hr
    rfl
end ColomboGeneralK2
