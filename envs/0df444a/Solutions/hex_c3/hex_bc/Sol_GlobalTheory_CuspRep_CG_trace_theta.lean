-- Prove2me | solution 1 for GlobalTheory.CuspRep.CG.trace_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:08:53.516966+00:00
-- url     : https://prove2.me/submissions/0b1f865e-0534-4ba6-9f18-adb79093b498

import Mathlib
import Definitions.hex_bb.hex_0b.Def_Development_AutomorphicArithmetic_IntegralCasts_Imports
import Definitions.hex_6c.hex_90.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EvalProd
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep.CG
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.CuspRep.CG
theorem _root_.solution {R : Type} [CommRing R] [StarRing R] (X : Matrix (Fin a) (Fin a) R) :
    (-(GlobalTheory.Tw.Phi a R * Xᴴ * (GlobalTheory.Tw.Phi a R)ᵀ)).trace = -star X.trace := by
  have h : (GlobalTheory.Tw.Phi a R)ᵀ * GlobalTheory.Tw.Phi a R = 1 := mul_eq_one_comm.1 (Phi_mul_transpose a R)
  rw [Matrix.trace_neg, Matrix.trace_mul_cycle, h, Matrix.one_mul, Matrix.trace_conjTranspose]
end GlobalTheory.CuspRep.CG
