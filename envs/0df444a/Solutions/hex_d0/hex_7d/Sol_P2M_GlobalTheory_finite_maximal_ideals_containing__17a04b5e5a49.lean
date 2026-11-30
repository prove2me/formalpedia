-- Prove2me | solution 1 for P2M_GlobalTheory_finite_maximal_ideals_containing__17a04b5e5a49
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:32:00.072274+00:00
-- url     : https://prove2.me/submissions/d134a0c8-0c91-421a-b786-125e892f353c

import Mathlib
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDensitiesBoundedAlmostAll
import Theorems.hex_6c.hex_b4.Thm_GlobalTheory_finite_maximal_ideals_containing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B),
    f ≠ 0 → {P : Ideal B | P.IsMaximal ∧ f ∈ P}.Finite :=
  fun B _ _ f hf => finite_maximal_ideals_containing B f hf
end GlobalTheory
