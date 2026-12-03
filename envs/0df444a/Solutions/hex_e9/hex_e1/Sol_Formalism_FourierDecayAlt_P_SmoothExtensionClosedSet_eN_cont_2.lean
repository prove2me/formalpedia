-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.eN_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:06.588162+00:00
-- url     : https://prove2.me/submissions/3825e11b-7a71-4286-8485-a831b6ecbdce

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Theorems.hex_d1.hex_d2.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_nsq_cont
import Theorems.hex_7a.hex_43.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_eN_eq_sqrt
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution : Continuous fun x : Fin n → ℂ => eN x := by
  have e : (fun x : Fin n → ℂ => eN x) = fun x => Real.sqrt (nsq x) := funext eN_eq_sqrt
  rw [e]
  exact Real.continuous_sqrt.comp nsq_cont
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
