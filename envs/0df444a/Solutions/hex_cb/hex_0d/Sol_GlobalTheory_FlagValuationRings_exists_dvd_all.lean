-- Prove2me | solution 1 for GlobalTheory.FlagValuationRings.exists_dvd_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:07.281544+00:00
-- url     : https://prove2.me/submissions/9bca1053-39a6-4b4d-b11d-4e9fa818af18

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_80.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackComposite
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_df.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlteration
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagExtensionOfSubbundle
import Definitions.hex_29.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModifFlag
import Definitions.hex_3a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDualRiemann
import Definitions.hex_91.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRiemannDataPull
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_f9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDegreeZeroHodgePullback
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_AffineThickening_Lifts_zero_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_59.hex_5a.Thm_GlobalTheory_RigidGeneric_Pulls_zero_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.Points GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.FlagValuationRings
namespace GlobalTheory.FlagValuationRings
theorem _root_.solution {A F : Type} [CommRing A] [IsDomain A] [ValuationRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] {ι : Type} [Finite ι] (w : ι → F) (hw : ∃ i, w i ≠ 0) :
    ∃ i, w i ≠ 0 ∧ ∀ j, ∃ a : A, algebraMap A F a * w i = w j := by
  obtain ⟨i₀, h₀⟩ := hw
  have : Nonempty ι := ⟨i₀⟩
  let v := ValuationRing.valuation A F
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (w i)
  have hne : w i ≠ 0 := fun h => h₀ (by
    have := hi i₀
    rw [h, map_zero, le_zero_iff] at this
    exact v.zero_iff.1 this)
  refine ⟨i, hne, fun j => ?_⟩
  have : w j / w i ∈ v.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ (hi j) zero_le
  obtain ⟨a, ha⟩ := (ValuationRing.mem_integer_iff A F _).1 this
  exact ⟨a, by rw [ha, div_mul_cancel₀ _ hne]⟩
end GlobalTheory.FlagValuationRings
