-- Prove2me | solution 1 for GlobalTheory.ArcCM.RunNum.archimedeanTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:03.702201+00:00
-- url     : https://prove2.me/submissions/e3380e83-690c-48ad-910a-e4bb3ace90a4

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_f5.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecConj
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_aa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NormCmArcCoefficientFunctionalLeStatement
import Definitions.hex_19.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmValueLineLengthConjEqStatement
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NdegLineOptionLe
import Definitions.hex_58.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFunctionalFiniteIntegralityBoundStatement
import Definitions.hex_b7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumCoefficientFunctionalLinearDegree
import Definitions.hex_89.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LamDegreeParameters
import Definitions.hex_73.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ModelsAtOfGoodLevel
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspFor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.RunNum
namespace GlobalTheory.ArcCM.RunNum
theorem _root_.solution (E : Type) [Field E] [NumberField E] {r : ℕ} (hr : 1 ≤ r) {La : ℝ} (hLa : 1 ≤ La) (c₁ : ℝ) :
    0 ≤ archP E r La c₁ := by
  unfold archP
  have h1 : 0 ≤ Real.log (max 1 c₁) := Real.log_nonneg (le_max_left _ _)
  have h2 : 0 ≤ Real.log La := Real.log_nonneg hLa
  have h3 : 0 ≤ Real.log (rdE E) := by
    refine Real.log_nonneg (Real.one_le_rpow ?_ (by positivity))
    unfold dE
    exact_mod_cast Int.one_le_abs (discr_ne_zero E)
  have h4 : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  linarith
end GlobalTheory.ArcCM.RunNum
