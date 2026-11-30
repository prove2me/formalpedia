-- Prove2me | Theorems.hex_01.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_cpt_base_change_dominates
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.cpt_base_change_dominates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:35:25.549635+00:00
-- url     : https://prove2.me/theorems/0186551d-8f09-4662-b98c-9a6b5e22fb3a
-- title:
--   Gaga Rat: cpt base change dominates
-- statement:
--   The Gaga Rat construction uses the cpt base change dominates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GagaLineGeneratorEmbedding.lean#L312-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GagaLineGeneratorEmbedding.lean#L312-L418

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.cpt_base_change_dominates (K C : Type) [Field K] [CharZero K] [Field C] [Algebra K C] (s : X ⟶ Sp K)
    [Algebra K Ω] (ξ : Sp Ω ⟶ X) (hξs : ξ ≫ s = spMap (algebraMap K Ω)) (hξ : IsCptGen ξ)
    (hCC : ConstClosed K Ω) :
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra C Ω') (i : Ω →+* Ω')
      (ξ' : Sp Ω' ⟶ pullback s (spMap (algebraMap K C))),
      ξ' ≫ pullback.snd s (spMap (algebraMap K C)) = spMap (algebraMap C Ω') ∧
      Dominates ξ' ξ (pullback.fst s (spMap (algebraMap K C))) i ∧ IsCptGen ξ' ∧
      ∀ p' : ↥(pullback s (spMap (algebraMap K C))),
        genPt ξ ⤳ pullback.fst s (spMap (algebraMap K C)) p' → genPt ξ' ⤳ p' := by sorry
