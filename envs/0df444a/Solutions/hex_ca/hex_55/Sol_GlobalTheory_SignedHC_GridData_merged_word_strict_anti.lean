-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.merged_word_strict_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:06.294857+00:00
-- url     : https://prove2.me/submissions/ba226095-55ee-424c-9108-bca194102400

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_e5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParameters
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_SignedHC_GridData_merged_word_succ_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution (G : GridData) (hga : 0 < G.ga) (hvb : 1 ≤ G.v G.k + G.b 1) {p p' : ℕ} (h : p < p')
    (hp' : p' ≤ 2 * G.m + 2 * (G.k - 1)) : G.mergedDecreasingWordPiZeroDZero p' < G.mergedDecreasingWordPiZeroDZero p := by
  induction p' with
  | zero => omega
  | succ p' ih =>
    have h1 := G.merged_word_succ_lt hga hvb (p := p') (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact h1.trans (ih h (by omega))
    · exact h1
end GlobalTheory.SignedHC.GridData
