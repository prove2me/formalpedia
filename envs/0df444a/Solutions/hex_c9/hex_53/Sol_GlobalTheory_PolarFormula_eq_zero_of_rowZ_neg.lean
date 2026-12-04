-- Prove2me | solution 1 for GlobalTheory.PolarFormula.eq_zero_of_rowZ_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:22.534496+00:00
-- url     : https://prove2.me/submissions/a6ac81a9-2f80-4c20-8f01-7e90dc894a8e

import Mathlib
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_5c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeight
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_1e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationOperatorFormulaGroupAndProjectors
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_92.hex_1b.Thm_GlobalTheory_LvT_KerLat_weight_rowZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.PolarFormula
namespace GlobalTheory.PolarFormula
theorem _root_.solution {O : Type} [CommRing O] {N : ℕ} (H : Fin N → ℤ) (h : MvPolynomial (Fin N × Fin N) O)
    (hh : IsWeightedHomogeneous (GlobalTheory.LvT.KerLat.rowZ N N) h H) (c : Fin N) (hc : H c < 0) : h = 0 := by
  ext d
  rw [coeff_zero]
  by_contra hd
  have e := congrFun (hh hd) c
  rw [GlobalTheory.LvT.KerLat.weight_rowZ] at e
  omega
end GlobalTheory.PolarFormula
