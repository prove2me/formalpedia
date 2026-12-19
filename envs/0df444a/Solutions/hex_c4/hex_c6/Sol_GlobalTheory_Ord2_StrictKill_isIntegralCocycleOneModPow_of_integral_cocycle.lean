-- Prove2me | solution 1 for GlobalTheory.Ord2.StrictKill.isIntegralCocycleOneModPow_of_integral_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T06:52:01.598046+00:00
-- url     : https://prove2.me/submissions/22bedba1-c794-40ec-a88f-8f23e10a855a

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCochainsGlueGlobalStatement
import Definitions.hex_fb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishesStatement
import Definitions.hex_65.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryModStatement
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScalingStatement
import Definitions.hex_6b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramifiedStatement
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDualCocycleCoboundaryOfVanishOnFixingStatement
import Definitions.hex_39.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergOrdinaryOfVanishingOnCycloKernelStatement
import Definitions.hex_8d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvarianceStatement
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommutatorDetNonzeroStatement
import Definitions.hex_71.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyUnramifiedLiftStatement
import Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairAlternatingNeOnCycloKernelStatement
import Definitions.hex_49.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EulerSystemTameClassScaleEnlargeCoefficientsStatement
import Definitions.hex_55.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherRest
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqComap
import Definitions.hex_9e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StrictVanishingDualOfLiterature
import Theorems.hex_10.hex_54.Thm_GlobalTheory_Ord2_StrictKill_cv_of_eq
import Theorems.hex_3b.hex_9b.Thm_GlobalTheory_Ord2_StrictKill_colRep_apply
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ce.hex_7b.Thm_GlobalTheory_CocInt_colRep_apply
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_TraceConj_colRep_apply
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.StrictKill
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.Ord2.StrictKill
theorem _root_.solution (c : Coef l) (n : ℕ) (W : R2 Ω l) (H : Subgroup (G ℚ Ω)) {a : G ℚ Ω → Fin 2 → Qbar l}
    (ha : a ∈ Z1 (Loc.colRep W)) (hint : ∀ s i, a s i ∈ c.O) : Coc1 c n W H a := by
  refine ⟨ha.1.continuousOn, hint, fun s _ t _ => cv_of_eq n ?_⟩
  rw [ha.2 s t, colRep_apply]
end GlobalTheory.Ord2.StrictKill
