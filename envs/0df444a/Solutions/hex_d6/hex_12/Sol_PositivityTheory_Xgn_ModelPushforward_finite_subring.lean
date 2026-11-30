-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.finite_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:44.17613+00:00
-- url     : https://prove2.me/submissions/06115470-4215-416d-9fbd-e31f5b277ac6

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_f2.hex_70.Thm_PositivityTheory_Xgn_ModelPushforward_finite_of_local
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {L : Type} [Field L]
namespace PositivityTheory.Xgn.ModelPushforward
theorem _root_.solution {A B : Subring L} (h : A ≤ B)
    (hint : letI := inclAlg h; Algebra.IsIntegral A B) (T : Set L) (hT : T.Finite) (hTB : T ⊆ B)
    (hl : ∀ M : Ideal B, M.IsMaximal → ∀ b : B, ∃ c : B, (c : L) ∈ Subring.closure ((A : Set L) ∪ T) ∧
      c ∉ M ∧ (c : L) * b ∈ Subring.closure ((A : Set L) ∪ T)) :
    letI := inclAlg h
    Module.Finite A B := by
  let _ := inclAlg h
  have key : ∀ x ∈ Subring.closure ((A : Set L) ∪ T), ∃ c : B, (c : L) = x ∧
      c ∈ Algebra.adjoin A ((↑) ⁻¹' T : Set B) := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨algebraMap A B ⟨x, hx⟩, rfl, Subalgebra.algebraMap_mem _ _⟩
      · exact ⟨⟨x, hTB hx⟩, rfl, Algebra.subset_adjoin hx⟩
    | zero => exact ⟨0, rfl, zero_mem _⟩
    | one => exact ⟨1, rfl, one_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl, hc⟩ := hx
      obtain ⟨d, rfl, hd⟩ := hy
      exact ⟨c + d, rfl, add_mem hc hd⟩
    | neg x _ hx =>
      obtain ⟨c, rfl, hc⟩ := hx
      exact ⟨-c, rfl, neg_mem hc⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, rfl, hc⟩ := hx
      obtain ⟨d, rfl, hd⟩ := hy
      exact ⟨c * d, rfl, mul_mem hc hd⟩
  refine finite_of_local ((↑) ⁻¹' T : Set B) (hT.preimage Subtype.val_injective.injOn) ?_
  intro M hM b
  obtain ⟨c, h1, h2, h3⟩ := hl M hM b
  obtain ⟨c', e', hc'⟩ := key _ h1
  obtain ⟨d', f', hd'⟩ := key _ h3
  obtain rfl : c' = c := Subtype.ext e'
  obtain rfl : d' = c' * b := Subtype.ext f'
  exact ⟨c', hc', h2, hd'⟩
end PositivityTheory.Xgn.ModelPushforward
