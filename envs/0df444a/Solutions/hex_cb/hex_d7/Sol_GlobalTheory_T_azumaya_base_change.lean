-- Prove2me | solution 1 for GlobalTheory.T.azumaya_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:47:43.301152+00:00
-- url     : https://prove2.me/submissions/ec46f655-60b0-4a58-b1ad-8ff5bd2a906a

import Mathlib
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChange
import Mathlib
import Definitions.hex_c3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChangeStatement
import Theorems.hex_92.hex_69.Thm_GlobalTheory_isAzumaya_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A S Λ : Type) [CommRing A] [CommRing S] [Algebra A S] [Ring Λ] [Algebra A Λ] [IsAzumaya A Λ] [Module.Free A Λ], IsAzumaya S (S ⊗[A] Λ) := by
  first | (exact @GlobalTheory.isAzumaya_baseChange) | (exact GlobalTheory.isAzumaya_baseChange) | (intros; apply GlobalTheory.isAzumaya_baseChange <;> assumption)
end _root_.GlobalTheory.T
