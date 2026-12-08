-- Prove2me | solution 3 for GlobalTheory.GLm.FirstPattern.front_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:30.573579+00:00
-- url     : https://prove2.me/submissions/a2d71933-06d9-4fd2-8c4a-08ae1d29107a

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_c2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjRenumber
import Definitions.hex_74.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrFirstPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.FirstPattern
theorem solution (N k s : ℕ) (h : k + s ≤ N) (a : Fin N) :
    ((front N k s h a : Fin N) : ℕ) = if (a : ℕ) < k then s + a else if (a : ℕ) < k + s then a - k else a := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
