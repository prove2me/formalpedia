-- Prove2me | solution 1 for GlobalTheory.WeilSplit.mul_det_cut
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:42.249093+00:00
-- url     : https://prove2.me/submissions/2731ea16-77bd-44ea-9630-959b4f0b1603

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_2f.hex_93.Thm_GlobalTheory_WeilSplit_mt_cut
import Theorems.hex_a9.hex_20.Thm_GlobalTheory_WeilSplit_mul_det_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
theorem solution (V : HSp D) (g : GA D V) {a : AE D} (ha : a * b = a) :
    a * (mt V (cut b hb hc V g)).det = a * (mt V g).det := by
  refine mul_det_eq a _ _ fun i j => ?_
  simp only [mt_cut, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (mt V g i j - (1 : Matrix _ _ (AE D)) i j) * ha
