-- Prove2me | solution 1 for GlobalTheory.HCF.commute_scalD_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:27:42.886344+00:00
-- url     : https://prove2.me/submissions/55e4d66b-d0b2-4072-a857-3e7b5087bcde

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialSolutionSpaceFiniteDimensioStatement
import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIooStatement
import Definitions.hex_84.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimContinuousNormLeOnIccOfDeterminedStatement
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurveStatement
import Definitions.hex_7b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSpanKilledScalarDerivaStatement
import Definitions.hex_34.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenforms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.HCF
theorem _root_.solution (c c' : ℂ) :
    Commute (scalD E a - algebraMap ℂ (Module.End ℂ (Sm E a)) c) (scalD E a - algebraMap ℂ (Module.End ℂ (Sm E a)) c') :=
  Commute.sub_left ((Commute.refl _).sub_right (Algebra.commute_algebraMap_right c' _))
    (Algebra.commute_algebraMap_left c _)
end GlobalTheory.HCF
