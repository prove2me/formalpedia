-- Prove2me | solution 1 for GlobalTheory.T.classGroup_dedekind_algClosed_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:30:08.565147+00:00
-- url     : https://prove2.me/submissions/d73961b3-9dd8-4c84-9a5a-029457a3818d

import Mathlib
import Definitions.hex_c5.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupDedekindAlgClosedDivisible
import Mathlib
import Definitions.hex_fe.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupDedekindAlgClosedDivisibleStatement
import Theorems.hex_0f.hex_f1.Thm_GlobalTheory_PicDiv_classGroup_divisible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), (q : k) ≠ 0 → ∀ c : ClassGroup B, ∃ d : ClassGroup B, d ^ q = c := by
  first | (exact @GlobalTheory.PicDiv.classGroup_divisible) | (exact GlobalTheory.PicDiv.classGroup_divisible) | (intros; apply GlobalTheory.PicDiv.classGroup_divisible <;> assumption)
end _root_.GlobalTheory.T
