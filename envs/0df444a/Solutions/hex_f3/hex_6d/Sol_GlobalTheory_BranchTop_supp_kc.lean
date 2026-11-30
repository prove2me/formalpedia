-- Prove2me | solution 1 for GlobalTheory.BranchTop.supp_kc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:57:03.564481+00:00
-- url     : https://prove2.me/submissions/ed7f0047-c201-4dcf-89a3-a3b9ad7450fc

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
namespace GlobalTheory.BranchTop
theorem _root_.solution {P : Ix R S → Ix R S → Prop} (hP : ∀ a b, P a b → sameBlock a b) {X : Mat R S}
    (hX : Supp P X) : IsKC X :=
  fun a b hab => hX a b fun h => hab (hP a b h)
end GlobalTheory.BranchTop
