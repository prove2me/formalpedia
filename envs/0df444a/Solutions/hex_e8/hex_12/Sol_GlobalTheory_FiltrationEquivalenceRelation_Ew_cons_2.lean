-- Prove2me | solution 2 for GlobalTheory.FiltrationEquivalenceRelation.Ew_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:11:27.891481+00:00
-- url     : https://prove2.me/submissions/97081626-2e0e-43e9-b0e1-2aa3f607d5b5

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
theorem solution {k : ℕ} (c d : Ix p q) (w : Fin k → Ix p q × Ix p q) (x : V) :
    Ew E (k + 1) (Fin.cons (c, d) w) x = Ew E k w (Nc E c d x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
