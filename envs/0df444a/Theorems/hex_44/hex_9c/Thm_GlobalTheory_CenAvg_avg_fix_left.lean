-- Prove2me | Theorems.hex_44.hex_9c.Thm_GlobalTheory_CenAvg_avg_fix_left
-- name    : GlobalTheory.CenAvg.avg_fix_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T04:06:11.279907+00:00
-- url     : https://prove2.me/theorems/449cf165-1971-53e0-9894-a9faf2e84f53
-- title:
--   Cen Avg: avg fix left
-- statement:
--   The Cen Avg construction uses the avg fix left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BilinearVacuumNonzeroCuspForm.lean#L226-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BilinearVacuumNonzeroCuspForm.lean#L226-L238

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_50.hex_84.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CompactAverageSmoothFamilyClosedUnderDerivatives
import Definitions.hex_28.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvariStatement
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorIntegralCommOfBoundedFiniteMeasureStatement
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageThetaFamilySmoothStatement
import Definitions.hex_fd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaHeisenbergDerivStatement
import Definitions.hex_e4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOneParamDerivOrthDecJoinedEqSumStatement
import Definitions.hex_dc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorFirstCommutesHeisenbergDerivativeSecStatement
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergDerivWeilTranslateContinuousCombinatioStatement
import Definitions.hex_af.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactRealPointsOfDefiniteHermitianSpaceDataStatement
import Definitions.hex_14.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BilinearVacuumNonzeroCuspForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CenAvg
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {A S A' : HSp D} {χA χS χS' χA' : (AE D)ˣ →* Circle} {oma : Om A S} {omb : Om S A'}
  {K : Type} [MeasurableSpace K]
variable (μ : Measure K) {j : K → GA D A} (c : K → ℂ) {G : WO A S → WO S A' → ℂ}

theorem GlobalTheory.CenAvg.avg_fix_left (ha : IsWeilDatumO ψ A S χA χS oma) (hj : ∀ k, j k ∈ GinfC A) {v : WO S A'}
    (hG : IsThetaFunO ψ A S fun u => G u v) {w : WO A S} (hw : w.map (infPart D) = 0)
    (h : heisO ψ A S w (fun u => G u v) = fun u => G u v) :
    heisO ψ A S w (fun u => avg oma μ j c G u v) = fun u => avg oma μ j c G u v := by sorry
