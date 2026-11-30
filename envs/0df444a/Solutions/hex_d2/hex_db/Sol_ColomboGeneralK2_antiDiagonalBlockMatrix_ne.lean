-- Prove2me | solution 1 for ColomboGeneralK2.antiDiagonalBlockMatrix_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:31.550836+00:00
-- url     : https://prove2.me/submissions/a28f22a6-47b4-44ea-a9e1-574b8e3c0c72

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution (w : I → R) (U : Finset I)
    (t u : {t // t ∈ U}) (h : t ≠ u) (a b : Fin 2) :
    antiDiagonalBlockMatrix w U (t, a) (u, b) = 0 := by
  simp [antiDiagonalBlockMatrix, h]
end ColomboGeneralK2
