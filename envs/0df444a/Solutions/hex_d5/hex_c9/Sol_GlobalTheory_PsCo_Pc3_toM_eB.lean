-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.toM_eB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T11:13:52.266487+00:00
-- url     : https://prove2.me/submissions/91291bf8-0495-41bc-8e5e-9b64fe960300

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_PsCo_Pc3_pB_conjTranspose
import Theorems.hex_de.hex_41.Thm_GlobalTheory_PsCo_Pc3_pB_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM inG Jm)
open GlobalTheory.PsCo.Pc1
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
variable {n : ℕ}
private theorem blockInLieAlgebra (ε : Fin n → Bool) (B : Mode ε → ℂ) : inG ε (pB ε B) := by
  unfold inG
  rw [pB_conjTranspose]
  ext a b
  simp only [Matrix.add_apply, Matrix.zero_apply, Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : ε a = ε b
  · rw [pB_ne ε B a b h]; simp
  · cases ha : ε a <;> cases hb : ε b <;> simp_all

private theorem blockExpMatrix (ε : Fin n → Bool) (B : Mode ε → ℂ) : toM (eB ε B) = NormedSpace.exp (pB ε B) := by
  have h := blockInLieAlgebra ε B
  rw [eB, Formalism.REAL.expG, dif_pos h]
  change (Matrix.isUnit_exp (((1 : ℝ) : ℂ) • pB ε B)).unit.val = _
  rw [IsUnit.unit_spec]
  simp

theorem solution (ε : Fin n → Bool) (B : Mode ε → ℂ) : toM (eB ε B) = NormedSpace.exp (pB ε B) := by
  exact blockExpMatrix ε B
