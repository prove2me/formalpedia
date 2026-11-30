-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Hw.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:47.447528+00:00
-- url     : https://prove2.me/submissions/a9a92968-71c0-4247-bddc-b0a3ed90f975

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
namespace Hw
theorem _root_.solution {ν : Ix p q → ℝ} {y z : V} (hy : Hw E ν y) (hz : Hw E ν z) : Hw E ν (y - z) :=
  ⟨fun a => by rw [map_sub, hy.1, hz.1, smul_sub],
   fun a b hab => by rw [map_sub, hy.2 a b hab, hz.2 a b hab, sub_zero]⟩
end Hw
end GlobalTheory.FiltrationEquivalenceRelation
