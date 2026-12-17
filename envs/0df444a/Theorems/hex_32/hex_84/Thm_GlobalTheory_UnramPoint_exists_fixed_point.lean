-- Prove2me | Theorems.hex_32.hex_84.Thm_GlobalTheory_UnramPoint_exists_fixed_point
-- name    : GlobalTheory.UnramPoint.exists_fixed_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:10.338545+00:00
-- url     : https://prove2.me/theorems/328436c2-d048-5337-8d92-2314e175823a
-- title:
--   Unram Point: exists fixed point
-- statement:
--   The Unram Point construction uses the exists fixed point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasUnramifiedIntegralFramedPointsOfGoodPlaces.lean#L146-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasUnramifiedIntegralFramedPointsOfGoodPlaces.lean#L146-L198

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_08.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedPointLiesOnComponentCmCurveField
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositumIntermediateFieldExistsPlaceValuationE
import Definitions.hex_c4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePointMemClosed
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_8e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsModelPushInvertibleOverCompleteDVR
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjugationActsOnCmTorsionByMultiplication
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeToStatement
import Definitions.hex_f5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsometryConjPointSplitUpToIndexStatement
import Definitions.hex_71.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexLinearOfPureTypesFiniteIndexStatement
import Definitions.hex_58.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedFieldOfInertiaPropertyStatement
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEllipticCurveIsPureHodgeEndomorphismBaseChangeStatement
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixesComplexFibrePureEndomorphismTorsionStatement
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmEllipticCurveGaloisTorsionSectionsStatement
import Definitions.hex_82.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasUnramifiedIntegralFramedPointsOfGoodPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_18.hex_a8.Thm_GlobalTheory_FixedPoint_exists_fixed_point
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.UnramPoint
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompRat GlobalTheory.CompRat.FixedConst
  GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FixedPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.UnramPoint.exists_fixed_point (hD : 1 ≤ Dw.p + Dw.q) {q : ℕ} (hq : q.Prime) (hqd : ¬ q ∣ 2 * H.d * (discr E).natAbs)
    (Z : Comp Xo c) :
    ∃ (N : ℕ) (x : Sp ℂ ⟶ Xo.XF c), ¬ q ∣ N ∧ x ≫ strK = spMap (algebraMap c.F ℂ) ∧
      (∀ p, x p ∈ (Z : Set (Xo.XF c))) ∧
      ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ c.F, τ a = a) → FixesCurve H τ (N * l.M') → spMap (τ : ℂ →+* ℂ) ≫ x = x := by sorry
