-- Prove2me | solution 1 for GlobalTheory.ColumnNormCompare.SizeRows.log_le_L_of_le_cond
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:29:35.161665+00:00
-- url     : https://prove2.me/submissions/c05b7b7f-9e52-4c54-9764-009fab871bf3

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLeLOfLeCond
import Theorems.hex_b9.hex_46.Thm_GlobalTheory_ColumnNormCompare_SizeRows_condE_le_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnNormCompare GlobalTheory.ColumnNormCompare.SizeRows
variable {D : D7} {large₂ : SizeData₂ D}
theorem solution (P : ParameterChoice' D large₂) {p : ℕ} (hp : 0 < p) (h : p ≤ LevelStarExponents.condE D) :
    Real.log p ≤ large₂.sc.L := by
  have h1 : (p : ℝ) ≤ Real.exp large₂.sc.L := le_trans (by exact_mod_cast h) (condE_le_b P)
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hp)).2 h1
