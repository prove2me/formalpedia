-- Prove2me | solution 1 for ColomboGeneralK2.canonicalTail_eraseIdx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:38.529145+00:00
-- url     : https://prove2.me/submissions/75ffcdeb-66fa-460e-8d03-d18f8d2939d8

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution (n : Nat) (k : Fin (2 * n + 1)) :
    (List.ofFn (fun row : Fin (2 * n + 1) ↦
      (Fin.succ row : Fin (2 * (n + 1))))).eraseIdx k =
      List.ofFn (fun row : Fin (2 * n) ↦ Fin.succ (k.succAbove row)) := by
  apply List.ext_get
  · rw [List.length_eraseIdx_of_lt (by simpa using k.isLt)]
    simp
  · intro row hleft hright
    simp only [List.get_eq_getElem, List.getElem_eraseIdx, List.getElem_ofFn]
    ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all
end ColomboGeneralK2
