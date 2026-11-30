-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.denseRange_inclR_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:39.916295+00:00
-- url     : https://prove2.me/submissions/2ebf4693-45ab-4cad-95f0-e053f1b0dee1

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c1.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlaces
import Theorems.hex_3f.hex_b3.Thm_GlobalTheory_CompanionTheory_SaGen_exists_tensCoord
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution [FiniteDimensional F E] {K₁ K₂ : Type} [NontriviallyNormedField K₁] [Algebra F K₁]
    [NontriviallyNormedField K₂] [Algebra F K₂]
    (h : DenseRange (fun f : F => (algebraMap F K₁ f, algebraMap F K₂ f))) :
    DenseRange (fun x : E => ((inclR K₁ x, inclR K₂ x) : (K₁ ⊗[F] E) × (K₂ ⊗[F] E))) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨ψ₁, c₁, s₁, h₁⟩ := exists_tensCoord K₁ b
  obtain ⟨ψ₂, c₂, s₂, h₂⟩ := exists_tensCoord K₂ b
  let G : (Fin (Module.finrank F E) → K₁ × K₂) → (K₁ ⊗[F] E) × (K₂ ⊗[F] E) :=
    fun w => (ψ₁ (fun i => (w i).1), ψ₂ (fun i => (w i).2))
  have hGc : Continuous G := (c₁.comp (by fun_prop)).prodMk (c₂.comp (by fun_prop))
  have hGs : Function.Surjective G := by
    rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := s₁ x
    obtain ⟨v, rfl⟩ := s₂ y
    exact ⟨fun i => (u i, v i), rfl⟩
  have hD : DenseRange (Pi.map fun (_ : Fin (Module.finrank F E)) (f : F) =>
      (algebraMap F K₁ f, algebraMap F K₂ f)) := DenseRange.piMap fun _ => h
  refine Dense.mono ?_ (hGs.denseRange.comp hD hGc)
  rintro _ ⟨c, rfl⟩
  refine ⟨∑ i, c i • b i, ?_⟩
  exact (Prod.ext (h₁ c) (h₂ c)).symm
end GlobalTheory.CompanionTheory.SaGen
