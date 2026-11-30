-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.rel_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:37:16.148524+00:00
-- url     : https://prove2.me/submissions/bb00203e-3431-4225-b4c8-188956c5940d

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Theorems.hex_6b.hex_bc.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_rel_of
import Theorems.hex_ee.hex_55.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_mem_of_rel
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_a5.hex_78.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_integral_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {a b c : B.Mat k r} (h1 : Rel z z' a b)
    (h2 : Rel z z' b c) : Rel z z' a c := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_of_rel hz hz' h1
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_of_rel hz hz' h2
  refine rel_of hz hz' ((PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz).mul_mem _ hx' _ hx)
    ((PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z' hz').mul_mem _ hy _ hy') ?_
  simp only [Matrix.mul_assoc]
end PI.UnitaryGroupMassFormula.DLm.Gram
