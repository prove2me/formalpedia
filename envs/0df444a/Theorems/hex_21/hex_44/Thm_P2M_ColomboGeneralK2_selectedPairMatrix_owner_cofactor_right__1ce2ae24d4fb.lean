-- Prove2me | Theorems.hex_21.hex_44.Thm_P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right__1ce2ae24d4fb
-- name    : P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right__1ce2ae24d4fb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:24.180958+00:00
-- url     : https://prove2.me/theorems/2144cb7f-61ab-546d-9dca-b2b03414df8b
-- title:
--   P2 M Colombo General K2 selected Pair Matrix owner cofactor right  1ce2ae24d4fb: P2 M Colombo General K2 selected Pair Matrix owner cofactor right  1ce2ae24d4fb
-- statement:
--   The P2 M Colombo General K2 selected Pair Matrix owner cofactor right  1ce2ae24d4fb construction uses the P2 M Colombo General K2 selected Pair Matrix owner cofactor right  1ce2ae24d4fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L229-L236
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADPf.lean#L229-L236

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}

theorem P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right__1ce2ae24d4fb {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        ((pairColumnEquiv (n + 1)) (h, 1)).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by sorry

alias «ColomboGeneralK2».«selectedPairMatrix_owner_cofactor_right'» := P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right__1ce2ae24d4fb
