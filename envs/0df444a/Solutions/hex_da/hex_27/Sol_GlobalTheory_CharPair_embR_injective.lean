-- Prove2me | solution 1 for GlobalTheory.CharPair.embR_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:16:11.721282+00:00
-- url     : https://prove2.me/submissions/a3103673-054b-4ad9-9bbb-30297e700f1e

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbedding
import Theorems.hex_d8.hex_c2.Thm_GlobalTheory_CharPair_leftInv_embR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair
namespace GlobalTheory.CharPair
theorem _root_.solution : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ), Function.Injective (embR P Q R h k) :=
  fun P Q R h k => Function.LeftInverse.injective (g := aeval (leftInvVal P Q R)) (leftInv_embR P Q R h k)
end GlobalTheory.CharPair
