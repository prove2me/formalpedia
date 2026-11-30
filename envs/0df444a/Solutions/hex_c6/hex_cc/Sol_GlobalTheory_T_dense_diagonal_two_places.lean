-- Prove2me | solution 1 for GlobalTheory.T.dense_diagonal_two_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:44.346418+00:00
-- url     : https://prove2.me/submissions/73881cc4-95f0-4f86-824a-1092a538d131

import Mathlib
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlacesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_CompanionTheory_SaGen_DensePair_denseRange_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {K₁ K₂ : Type} [Field K₁] [Algebra F K₁] [TopologicalSpace K₁] [Field K₂] [Algebra F K₂] [TopologicalSpace K₂] (P₁ : PlaceMap F K₁) (P₂ : PlaceMap F K₂) {A₁ B₁ : Finset (InfinitePlace F)} {A₂ B₂ : Finset (HeightOneSpectrum (𝓞 F))}, IsPlacesIdem A₁ A₂ (P₁.inj 1) → IsPlacesIdem B₁ B₂ (P₂.inj 1) → Disjoint A₁ B₁ → Disjoint A₂ B₂ → DenseRange (fun f : F => (algebraMap F K₁ f, algebraMap F K₂ f)) := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.DensePair.denseRange_pair | exact GlobalTheory.CompanionTheory.SaGen.DensePair.denseRange_pair | (intros; apply GlobalTheory.CompanionTheory.SaGen.DensePair.denseRange_pair <;> assumption)
end _root_.GlobalTheory.T
