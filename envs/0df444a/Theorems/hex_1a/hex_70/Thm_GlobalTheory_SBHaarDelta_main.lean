-- Prove2me | Theorems.hex_1a.hex_70.Thm_GlobalTheory_SBHaarDelta_main
-- name    : GlobalTheory.SBHaarDelta.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:03:51.907636+00:00
-- url     : https://prove2.me/theorems/1a7086b0-9fa7-5034-bb5d-0d550dd4137c
-- title:
--   SBHaar Delta: main
-- statement:
--   The SBHaar Delta construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L259-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L259-L333

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_dd.hex_c0.Thm_GlobalTheory_IntegerScalarIntegral_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_61.hex_f6.Thm_GlobalTheory_IsotropicVectorExistence_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_IterativeScalingBound_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.SBHaarDelta
open scoped Topology

theorem GlobalTheory.SBHaarDelta.main : ∀ {F : Type} [Field F] [NumberField F] (v : Pl F) {a b : ℕ} (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
    ∀ (P : Matrix (Fin (b + 2)) (Fin (b + 2)) (Fv F v)) (Q : Matrix (Fin (a + (b + 2))) (Fin (a + (b + 2))) (Fv F v)),
    IsUnit P.det → IsUnit Q.det →
    ∀ Λ : (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v) → ℂ) → ℂ,
    (∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), ∀ g ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)),
      Λ (f + g) = Λ f + Λ g) →
    (∀ z : ℂ, ∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), Λ (z • f) = z * Λ f) →
    (∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), ∀ (r : Fin (a + (b + 2)) → Fv F v) (c : Fin b → Fv F v),
      Λ (fun Z => f (Z + P * insS (0 : Matrix (Fin b) (Fin (a + b)) (Fv F v)) r c 0 * Q)) = Λ f) →
    (∀ U : Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v),
      (∀ (r : Fin (a + (b + 2)) → Fv F v) (c : Fin b → Fv F v),
        ∑ i, ∑ j, U i j * insS (0 : Matrix (Fin b) (Fin (a + b)) (Fv F v)) r c 0 i j = 0) →
      ∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), ∀ f₁ ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)),
        (∀ Z : Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v), f₁ (P * Z * Q) = ψ (∑ i, ∑ j, U i j * Z i j) * f (P * Z * Q)) → Λ f₁ = Λ f) →
    ∃ κ : ℂ, ∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)),
      Λ f = κ * ∫ r, ∫ c, f (P * insS (0 : Matrix (Fin b) (Fin (a + b)) (Fv F v)) r c 0 * Q) ∂(haarVec v b) ∂(haarVec v (a + (b + 2))) := by sorry
