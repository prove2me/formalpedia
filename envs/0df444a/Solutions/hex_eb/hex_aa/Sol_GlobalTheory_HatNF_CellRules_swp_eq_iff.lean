-- Prove2me | solution 1 for GlobalTheory.HatNF.CellRules.swp_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:42:45.755532+00:00
-- url     : https://prove2.me/submissions/44d1ac7c-547a-404e-9c6f-1af84056cee7

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Definitions.hex_13.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftOfSmoothComm
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_e5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CellMulExp
import Theorems.hex_21.hex_3a.Thm_PI_QnWCellW_swp_swp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.CellRules
open Matrix Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {k r : ℕ}
namespace GlobalTheory.HatNF.CellRules
theorem _root_.solution (p q : Fin (2 * r + k + 1)) : PI.QnWCellW.swp k r p = q ↔ p = PI.QnWCellW.swp k r q := by
  constructor
  · rintro rfl; rw [PI.QnWCellW.swp_swp]
  · rintro rfl; rw [PI.QnWCellW.swp_swp]
end GlobalTheory.HatNF.CellRules
