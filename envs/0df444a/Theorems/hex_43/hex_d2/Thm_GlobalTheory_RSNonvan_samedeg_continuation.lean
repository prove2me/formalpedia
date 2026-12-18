-- Prove2me | Theorems.hex_43.hex_d2.Thm_GlobalTheory_RSNonvan_samedeg_continuation
-- name    : GlobalTheory.RSNonvan.samedeg_continuation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:21:42.735285+00:00
-- url     : https://prove2.me/theorems/43d27875-27f3-5c80-9cd0-d583f283041e
-- title:
--   RSNonvan: samedeg continuation
-- statement:
--   The RSNonvan construction uses the samedeg continuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergSameDegreeMeromorphicContinuation.lean#L119-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergSameDegreeMeromorphicContinuation.lean#L119-L175

import Mathlib
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralContinuationNearRealHalfLinePoleOneStatement
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_3a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedThetaIntegralEqMulPartialRankinSelbergLStatement
import Definitions.hex_38.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleLogAbsoluteValueEqLogIdeleModuleStatement
import Definitions.hex_02.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNatMultipleIntegralFiniteAdelesIffIdealFiniteStatement
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfNeOfHasCentChar
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurableCompInfGLProd
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_06.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergSameDegreeMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.UnitaryBC
  GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.RSNonvan
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RSNonvan

theorem GlobalTheory.RSNonvan.samedeg_continuation : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (σ σ' : CG E a), 1 ≤ a → σ.IsUnitary → σ'.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), IsGood T → UnrOutside T σ → UnrOutside T σ' → ∃ F : ℂ → ℂ, (∀ x : ℝ, 0 < x → AnalyticAt ℂ F (x : ℂ)) ∧ (σ ≠ σ' → F 1 = 0) ∧ ∀ x : ℝ, 1 < x → HasProd (fun w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} => lfac σ σ' (x : ℂ) w.1) (F x / ((x : ℂ) - 1)) := by sorry
