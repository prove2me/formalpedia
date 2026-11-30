-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.Low_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:49:25.807569+00:00
-- url     : https://prove2.me/submissions/eda33e88-356b-421b-9793-011ed8b19613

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
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (u : V) {a b : Ix p q} (hab : posC a b) {x : V} (hx : x ∈ Low E u) :
    E b a x ∈ Low E u :=
  Submodule.mem_sInf.mpr fun N hN => hN.2 a b hab x (Submodule.mem_sInf.mp hx N hN)
end GlobalTheory.FiltrationEquivalenceRelation
