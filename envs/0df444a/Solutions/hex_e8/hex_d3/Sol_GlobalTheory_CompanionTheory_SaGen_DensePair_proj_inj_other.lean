-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.DensePair.proj_inj_other
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:57:23.712236+00:00
-- url     : https://prove2.me/submissions/3ed5c6d0-07f9-46af-80bd-906db293bc6a

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces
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
theorem _root_.solution (P₁ : PlaceMap F K₁) (P₂ : PlaceMap F K₂) (h : P₁.inj 1 * P₂.inj 1 = 0) (x : K₂) :
    P₁.proj (P₂.inj x) = 0 := by
  have e : P₂.inj x = P₂.inj 1 * P₂.inj x := by
    have := P₂.inj_proj (P₂.inj x)
    rwa [P₂.proj_inj] at this
  have h0 : P₁.proj (P₂.inj 1) = 0 := by
    have := congrArg P₁.proj h
    rwa [map_mul, P₁.proj_inj, one_mul, map_zero] at this
  rw [e, map_mul, h0, zero_mul]
end GlobalTheory.CompanionTheory.SaGen.DensePair
