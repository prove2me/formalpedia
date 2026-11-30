-- Prove2me | solution 1 for ColomboGeneralK2.pairCol_delete_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:12.689066+00:00
-- url     : https://prove2.me/submissions/5fb58114-685d-4b6e-ab77-7049cafa4610

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat} (h : Fin (n + 1))
    (q : Fin n) (side : Fin 2) :
    (pairCol (n + 1) h 0).succAbove
        ((reducedPairCol h).succAbove (pairCol n q side)) =
      pairCol (n + 1) (h.succAbove q) side := by
  ext
  simp only [pairCol, pairColumnEquiv, Equiv.trans_apply, finCongr_apply,
    reducedPairCol]
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all <;> omega
end ColomboGeneralK2
