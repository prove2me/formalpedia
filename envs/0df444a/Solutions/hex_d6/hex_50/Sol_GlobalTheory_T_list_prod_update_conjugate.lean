-- Prove2me | solution 1 for GlobalTheory.T.list_prod_update_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:56.929611+00:00
-- url     : https://prove2.me/submissions/d46a2deb-3d28-447c-9979-6fd9386bc570

import Mathlib
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugate
import Mathlib
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugateStatement
import Theorems.hex_39.hex_d7.Thm_GlobalTheory_list_prod_ofFn_update_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M : Type) [Group M] (k : ℕ) (f : Fin k → M) (j : Fin k) (y : M),
    (List.ofFn (Function.update f j (f j * y))).prod =
      (List.ofFn f).prod * ((List.ofFn fun i => if j < i then f i else 1).prod⁻¹ * y *
        (List.ofFn fun i => if j < i then f i else 1).prod) := by
  first | exact @GlobalTheory.list_prod_ofFn_update_mul_right | exact GlobalTheory.list_prod_ofFn_update_mul_right | (intros; apply GlobalTheory.list_prod_ofFn_update_mul_right <;> assumption)
end _root_.GlobalTheory.T
