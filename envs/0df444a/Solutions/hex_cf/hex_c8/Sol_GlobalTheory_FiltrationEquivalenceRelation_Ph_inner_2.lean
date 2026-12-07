-- Prove2me | solution 2 for GlobalTheory.FiltrationEquivalenceRelation.Ph_inner
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:07.119829+00:00
-- url     : https://prove2.me/submissions/cf9ae88a-b4a2-4737-bbaf-3507dc036354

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
theorem solution (k : ℕ) (x y : V) :
    ⟪Ph E π k x, Ph E π k y⟫_ℂ = ∑ w, ⟪π (Ew E k w x), π (Ew E k w y)⟫_ℂ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
