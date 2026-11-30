-- Prove2me | solution 1 for GlobalTheory.CuspRep.CG.IsCsd.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:06:26.935508+00:00
-- url     : https://prove2.me/submissions/24e14f60-73c6-40e6-a624-4adef4934a82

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
import Theorems.hex_8b.hex_84.Thm_GlobalTheory_CuspRep_CG_isCsd_ofChar
import Theorems.hex_9b.hex_28.Thm_GlobalTheory_CuspRep_CG_thetaInv_of
import Theorems.hex_dd.hex_ca.Thm_GlobalTheory_CuspRep_CG_thetaInv_one_iff
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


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
namespace IsCsd
theorem _root_.solution {π : CG L a} {χ : HChar L} (hχ : (ofChar χ).IsCsd) (h : π.IsCsd) : (π.twist χ).IsCsd := by
  obtain ⟨h1, h2⟩ := (thetaInv_one_iff χ).1 ((isCsd_ofChar χ).1 hχ)
  induction π using Quotient.inductionOn
  exact CuspSub.IsCsd.twist h (thetaInv_of h1 h2)
end IsCsd
end GlobalTheory.CuspRep.CG
