-- Prove2me | Theorems.hex_04.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Flat_QuotLoc_eq_at_zero_of_eqOn
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.QuotLoc.eq_at_zero_of_eqOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:46:08.704243+00:00
-- url     : https://prove2.me/theorems/0412cea6-beae-5adc-afd4-7bdc0925e7ef
-- title:
--   Quot Loc: eq at zero of eq On
-- statement:
--   The Quot Loc construction uses the eq at zero of eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodLatticeOnPuncturedDisc.lean#L79-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodLatticeOnPuncturedDisc.lean#L79-L111

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_45.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionTensorPullbackRingHomBijective
import Definitions.hex_30.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsConstAddEquivOfRangeEq
import Definitions.hex_2b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicGroupLawGermStatement
import Definitions.hex_06.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SaturatedLatticeQuotientCountStatement
import Definitions.hex_26.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeOnPuncturedDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.QuotLoc
open Matrix Metric Filter Topology GroundTheory.Heights₂.Heights.Regular
variable {n a : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.QuotLoc.eq_at_zero_of_eqOn {F : Type*} [TopologicalSpace F] [T2Space F]
    {f f' : (Fin n → ℂ) → F} (hf : ContinuousAt f 0) (hf' : ContinuousAt f' 0)
    (he : ∀ z ∈ {z | z ∈ ball (0 : Fin n → ℂ) 1 ∧ ∀ i : Fin n, i.val < a → z i ≠ 0}, f z = f' z) :
    f 0 = f' 0 := by sorry
