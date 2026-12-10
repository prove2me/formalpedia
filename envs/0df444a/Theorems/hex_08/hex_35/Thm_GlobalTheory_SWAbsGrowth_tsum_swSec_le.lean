-- Prove2me | Theorems.hex_08.hex_35.Thm_GlobalTheory_SWAbsGrowth_tsum_swSec_le
-- name    : GlobalTheory.SWAbsGrowth.tsum_swSec_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:18:02.760392+00:00
-- url     : https://prove2.me/theorems/0835ae58-8171-5e31-a145-02a2ad2b7ed2
-- title:
--   SWAbs Growth: tsum sw Sec le
-- statement:
--   The SWAbs Growth construction uses the tsum sw Sec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilLagrangianTermsAbsTsumLeHeightPoly.lean#L169-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SiegelWeilLagrangianTermsAbsTsumLeHeightPoly.lean#L169-L214

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_b5.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingMapThetaIdentityAnyWeilData
import Definitions.hex_67.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionIntegrableAndContinuous
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_2f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelHeightFinitePlaceDoublingEmbeddingLeOne
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_07.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightIoLe
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_ea.hex_11.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DblVacAtInhabited
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_4f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DblApply
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalSourceActsOnOrientedThetaBySubstitution
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubledLagrangianTermFrameIndependent
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelEisensteinDoubledThetaTermsEqLagrangianIntStatement
import Definitions.hex_21.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermsAbsTsumLeHeightPoly
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SWAbsGrowth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero delta)
open scoped NNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SWAbsGrowth.tsum_swSec_le {ψ : AddChar (AF D.host.F) ℂ} {A B : HSp D} {χ : (AE D)ˣ →* Circle}
    {omh : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)} (hω : IsWeilDatumO ψ (dblSp A) B 1 χ omh)
    (hb : 2 * A.rank < B.rank)
    {ν : Measure (WO A B)} {𝓕 : Set (WO A B)} (hν : IsCovolOne (ratL B A) ν 𝓕) {φ : WO (dblSp A) B → ℂ}
    (hφ : IsThetaFunO ψ (dblSp A) B φ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ y, ∑' q : GlobalTheory.Eis.SiegelCosets A,
      ‖swSec A B omh ν 𝓕 φ ((q.out : GQ (dblSp A)) * y)‖ₑ ≤ ENNReal.ofReal (C * GlobalTheory.Grow.height (dblSp A) y ^ M) := by sorry
