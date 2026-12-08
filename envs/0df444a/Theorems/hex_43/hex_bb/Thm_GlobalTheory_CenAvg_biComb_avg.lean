-- Prove2me | Theorems.hex_43.hex_bb.Thm_GlobalTheory_CenAvg_biComb_avg
-- name    : GlobalTheory.CenAvg.biComb_avg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T04:08:11.611584+00:00
-- url     : https://prove2.me/theorems/43bbf376-caff-5947-b71f-173a7557b6ae
-- title:
--   Cen Avg: bi Comb avg
-- statement:
--   The Cen Avg construction uses the bi Comb avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BilinearVacuumNonzeroCuspForm.lean#L295-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BilinearVacuumNonzeroCuspForm.lean#L295-L323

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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable [TopologicalSpace K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] {c}

theorem GlobalTheory.CenAvg.biComb_avg (ha : IsWeilDatumO ψ A S χA χS oma) (hb : IsWeilDatumO ψ S A' χS' χA' omb) (hB : BiAct D)
    (hjc : Continuous j) (hj : ∀ k, j k ∈ GinfC A) (hc : Continuous c) (hG : IsBiTheta ψ A S A' G)
    {e : WO A S →₀ ℂ} {e' : WO S A' →₀ ℂ} (he : IsFinComb e) (he' : IsFinComb e') :
    biComb ψ A S A' e e' (avg oma μ j c G) = avg oma μ j c (biComb ψ A S A' e e' G) := by sorry
