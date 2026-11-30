-- Prove2me | solution 1 for ColomboGeneralK2.erasePairVector_eq_eraseIdx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:50.679218+00:00
-- url     : https://prove2.me/submissions/92dd8d83-c3f1-4394-a108-05b8547f20ab

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol



set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution {I : Type*} {n : Nat}
    (v : List.Vector I (n + 1)) (h : Fin (n + 1)) :
    erasePairVector v h = v.eraseIdx h := by
  apply List.Vector.ext
  intro q
  simp only [erasePairVector, List.Vector.get_ofFn]
  rcases v with ⟨l, hl⟩
  rcases h with ⟨h, hh⟩
  rcases q with ⟨q, hq⟩
  simp only [List.Vector.get, List.Vector.eraseIdx]
  simp only [List.get_eq_getElem]
  simp only [List.getElem_eraseIdx]
  simp only [Fin.succAbove, Fin.lt_def]
  have hcast : ((⟨q, hq⟩ : Fin n).castSucc : Nat) = q := rfl
  dsimp only [Fin.cast, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
  by_cases hqh : q < h <;> simp only [hqh, ↓reduceIte, ↓reduceDIte]
end ColomboGeneralK2
