-- Prove2me | Theorems.hex_19.hex_55.Thm_Gp91_WG_exists_coef_family
-- name    : Gp91.WG.exists_coef_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:50:56.676478+00:00
-- url     : https://prove2.me/theorems/19550bd8-7d26-5c77-b267-26170428a501
-- title:
--   WG: exists coef family
-- statement:
--   The WG construction uses the exists coef family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WaveBallEstimateWeightedDualAlt.lean#L97-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WaveBallEstimateWeightedDualAlt.lean#L97-L137

import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_13.hex_9d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingUniformConstantStatement
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_19.hex_ce.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentClosureStatement
import Definitions.hex_08.hex_26.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorWeightedBesselGapStatement
import Definitions.hex_91.hex_b2.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalSpanDualStatement
import Definitions.hex_b4.hex_a8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CapelliKFiniteCoefficient
import Definitions.hex_c0.hex_6e.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsKTypeNonzeroBessel
import Definitions.hex_89.hex_b5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingGapDecayStatement
import Definitions.hex_a8.hex_87.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselPeriodAdjointPairStatement
import Definitions.hex_43.hex_f7.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsFamilyFunctionalsStatement
import Definitions.hex_02.hex_95.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyThroughDiscreteSeries
import Mathlib
import Definitions.hex_02.hex_49.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalCoefficient
import Definitions.hex_99.hex_f0.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalSpan
import Definitions.hex_d6.hex_fc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsCoefContinuousOn
import Definitions.hex_d3.hex_f3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HsqNonneg
import Definitions.hex_e4.hex_2d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_N1AddEZLe
import Definitions.hex_41.hex_0b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BaseRepCapelliEigenDual
import Definitions.hex_53.hex_27.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentClosure
import Definitions.hex_37.hex_86.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentRecursion
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Definitions.hex_1f.hex_ba.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveBallEstimateWeightedDualAlt
import Theorems.hex_03.hex_35.Thm_CompanionTheory_WaveGrid_Ball_exists_coef_family
import Theorems.hex_c9.hex_1c.Thm_CompanionTheory_WaveGrid_MomL_ew_sum_le
import Theorems.hex_8e.hex_3b.Thm_CompanionTheory_WaveGrid_MomL_fixes_wedge
import Theorems.hex_2b.hex_f2.Thm_CompanionTheory_WaveGrid_MomL_herm_wedge
import Theorems.hex_48.hex_ef.Thm_CompanionTheory_WaveGrid_MomL_length_wedge
import Theorems.hex_be.hex_22.Thm_CompanionTheory_WaveGrid_MomL_meas_mnr
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base
import Theorems.hex_0d.hex_07.Thm_GlobalTheory_exists_coef_family
import Theorems.hex_8e.hex_26.Thm_Gp91_GlobalTheory_exists_coef_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.BallW
open CompanionTheory.WaveGrid.MomL (fvL mnr momL SupL fixes_wedge herm_wedge length_wedge meas_mnr ew_sum_le)
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91 Gp91.WG

theorem Gp91.WG.exists_coef_family : HypsG → ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (R : (Fin (2 * P.r + P.k + 1) → ℤ) → Rep P.k P.r) (l : ∀ ν, (R ν).H → Wp) (l' : ∀ ν, (R ν).H → Wq) (dg : (Fin (2 * P.r + P.k + 1) → ℤ) → ℝ) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (s₀ : ℂ) (ν₀ : Fin (2 * P.r + P.k + 1) → ℤ), n1 ν₀ ≤ q0 → IsFamG lam q0 R → (haveI := FiniteDimensional.complete ℂ Wp; SideFam p.T.base.z p.T.base.π p.T.base.μW p.T.base.μN p.T.base.μG q0 R l dg) → (haveI := FiniteDimensional.complete ℂ Wq; SideFam p.T.base.z' p.T.base.π' p.T.base.μW' p.T.base.μN p.T.base.μG q0 R l' dg) → IsCoef (R ν₀) (l ν₀) (l' ν₀) f s₀ → s₀ ≠ 0 → ∃ (s : (Fin (2 * P.r + P.k + 1) → ℤ) → ℂ) (J : (Fin (2 * P.r + P.k + 1) → ℤ) → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (t : ℝ), 0 < t ∧ J ν₀ = (fun g => (t : ℂ) • f g) ∧ (NzOn (R ν₀) (l ν₀) ∧ NzOn (R ν₀) (l' ν₀)) ∧ (∀ ν, n1 ν ≤ q0 → NzOn (R ν) (l ν) → NzOn (R ν) (l' ν) → IsCoef (R ν) (l ν) (l' ν) (J ν) (s ν) ∧ ‖s ν‖ = dg ν) ∧ (∀ ν, ¬ (n1 ν ≤ q0 ∧ NzOn (R ν) (l ν) ∧ NzOn (R ν) (l' ν)) → J ν = 0) := by sorry
