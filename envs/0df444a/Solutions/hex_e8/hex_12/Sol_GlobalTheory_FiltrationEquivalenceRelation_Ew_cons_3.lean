-- Prove2me | solution 3 for GlobalTheory.FiltrationEquivalenceRelation.Ew_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:19.565901+00:00
-- url     : https://prove2.me/submissions/688a6b90-2ecd-4c2a-852f-170483879116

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Fin.cons; first | rfl | omega | ring | norm_num | simp_all | grind)
