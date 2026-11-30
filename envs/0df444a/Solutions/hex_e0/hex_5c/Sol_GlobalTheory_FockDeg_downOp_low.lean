-- Prove2me | solution 1 for GlobalTheory.FockDeg.downOp_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:05:59.899376+00:00
-- url     : https://prove2.me/submissions/cb009191-6b1f-4c49-9e4b-cd146f9618bd

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Theorems.hex_3c.hex_af.Thm_GlobalTheory_FockDeg_pderiv_eq_zero_of_deg_zero
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_FockDeg_downOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {p q r s : ℕ}
namespace GlobalTheory.FockDeg
theorem _root_.solution (M : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d : ℕ) (P : Pol p q r s) (hd : d < 2)
    (hP : P ∈ homog (Ix p q × Ix r s) d) : downOp M P = 0 := by
  rw [downOp_apply]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
  have := IsHomogeneous.pderiv (i := l') hP
  rw [show d - 1 = 0 by omega] at this
  rw [pderiv_eq_zero_of_deg_zero this, smul_zero]
end GlobalTheory.FockDeg
