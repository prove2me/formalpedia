-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.DensePair.proj_idem_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:35.291874+00:00
-- url     : https://prove2.me/submissions/c3eb5481-e309-4b3a-b38b-99c389c1258d

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces
import Theorems.hex_9b.hex_15.Thm_GlobalTheory_CompanionTheory_SaGen_DensePair_idem_mul_of_subset
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.DensePair
variable {F : Type} [Field F] [NumberField F]
variable {K₁ K₂ : Type} [Field K₁] [Algebra F K₁] [TopologicalSpace K₁] [Field K₂] [Algebra F K₂]
  [TopologicalSpace K₂]
namespace GlobalTheory.CompanionTheory.SaGen.DensePair
theorem _root_.solution (P : PlaceMap F K₁) {A₁ B₁ : Finset (InfinitePlace F)}
    {A₂ B₂ : Finset (HeightOneSpectrum (𝓞 F))} {d : AF F} (hP : IsPlacesIdem A₁ A₂ (P.inj 1))
    (hd : IsPlacesIdem B₁ B₂ d) (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) : P.proj d = 1 := by
  have h := congrArg P.proj (idem_mul_of_subset hP hd h₁ h₂)
  rwa [map_mul, P.proj_inj, mul_one] at h
end GlobalTheory.CompanionTheory.SaGen.DensePair
