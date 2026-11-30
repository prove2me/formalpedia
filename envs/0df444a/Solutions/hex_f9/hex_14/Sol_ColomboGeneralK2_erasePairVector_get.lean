-- Prove2me | solution 1 for ColomboGeneralK2.erasePairVector_get
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:17:55.323398+00:00
-- url     : https://prove2.me/submissions/afdefdfc-c7e4-4147-a31e-511bd971ba42

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat} (pairs : List.Vector I (n + 1))
    (h : Fin (n + 1)) (q : Fin n) :
    (erasePairVector pairs h).get q = pairs.get (h.succAbove q) := by
  simp [erasePairVector]
end ColomboGeneralK2
