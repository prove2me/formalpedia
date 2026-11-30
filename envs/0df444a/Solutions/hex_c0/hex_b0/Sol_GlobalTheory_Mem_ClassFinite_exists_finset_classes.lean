-- Prove2me | solution 1 for GlobalTheory.Mem.ClassFinite.exists_finset_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:22:10.300021+00:00
-- url     : https://prove2.me/submissions/b8076d45-3e76-45fc-a32c-494d7b3f5c99

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_74.hex_48.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsFiniteUnitaryClassesOfDualEqSmul_87ddafdad67ddc06
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Theorems.hex_ea.hex_0e.Thm_GlobalTheory_Mem_ClassFinite_mem_unitary_iff
import Theorems.hex_c8.hex_0d.Thm_GlobalTheory_Mem_ClassFinite_baseChange_mem
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_Mem_ClassFinite_intLat_fg
import Theorems.hex_06.hex_23.Thm_GlobalTheory_Mem_ClassFinite_span_intLat
import Theorems.hex_b6.hex_96.Thm_GlobalTheory_Mem_ClassFinite_hermA_transpose
import Theorems.hex_7c.hex_c2.Thm_GlobalTheory_Mem_ClassFinite_exists_finite_translates
import Theorems.hex_30.hex_da.Thm_GlobalTheory_Mem_ClassFinite_exists_finite_cosets
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_d7.hex_38.Thm_GlobalTheory_Mem_Vol_StabGroup_exists_compact_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory.AdLat
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ClassFinite
namespace GlobalTheory.Mem.ClassFinite
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ K : Subgroup (HA (Af F) σ J), IsOpen (K : Set (HA (Af F) σ J)) → ∃ S : Finset (HA (Af F) σ J), ∀ g : HA (Af F) σ J, ∃ γ : HFinIn (Af F) σ J, ∃ s ∈ S, ∃ k ∈ K, g = γ • (s * k) := by
  classical
  intro F E _ _ _ _ _ σ hσ M J hJ K hK
  obtain ⟨h1, h2, h3, h4⟩ := hσ
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : Algebra.IsQuadraticExtension F E := ⟨h3⟩
  have : IsCMField E := IsCMField.ofCMExtension F E
  have hc : ∀ x, σ x = IsCMField.complexConj E x := fun x => by
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
    apply φ.injective
    rw [h4, IsCMField.complexEmbedding_complexConj]
    rfl
  obtain ⟨c, rfl⟩ : ∃ c : E ≃ₐ[F] E, (c : E →ₐ[F] E) = σ :=
    ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), rfl⟩
  have : IsModuleTopology (FiniteAdeleRing (𝓞 F) F) (FiniteAdeleRing (𝓞 F) F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (FiniteAdeleRing (𝓞 F) F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (FiniteAdeleRing (𝓞 F) F) _
  have : IsTopologicalGroup (HA (FiniteAdeleRing (𝓞 F) F) (c : E →ₐ[F] E) J) :=
    inferInstanceAs (IsTopologicalGroup (HR (FiniteAdeleRing (𝓞 F) F) (c : E →ₐ[F] E) J))
  have := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  obtain ⟨C, hC, hCe⟩ := StabGroup.exists_compact_entries F E (intLat E M) intLat_fg span_intLat
  obtain ⟨C', hC', hCe'⟩ := exists_compact_of_entries (FiniteAdeleRing (𝓞 F) F)
    (c : E →ₐ[F] E) J hJ.2 C hC
  obtain ⟨T, hT⟩ := exists_finite_cosets K hK C' hC'
  obtain ⟨S, hS, H⟩ := exists_finite_translates c hc Jᵀ (fun a b => hJ.1 a b)
    (by rw [Matrix.det_transpose]; exact hJ.2) (HA.mat (FiniteAdeleRing (𝓞 F) F) (c : E →ₐ[F] E) J)
    (fun a x y => by
      rw [hermA_transpose, hermA_transpose]
      exact (mem_unitary_iff _ _ _).1 a.2 y x)
  refine ⟨Finset.image₂ (· * ·) hS.toFinset T, fun g => ?_⟩
  obtain ⟨s, hs, γ, hγ, hz⟩ := H g
  have hh : ∀ x y, ReciprocityTheory.ChartRestriction.G.FD.herm Jᵀ x y = Formalism.UG.hform ((c : E →ₐ[F] E) : E →+* E) J y x :=
    fun x y => by
      unfold ReciprocityTheory.ChartRestriction.G.FD.herm Formalism.UG.hform
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, mul_comm (x j), ← mul_assoc, ReciprocityTheory.ChartRestriction.G.FD.cc, ← hc]
      rfl
  have hγU : γ ∈ Formalism.UG.UJ ((c : E →ₐ[F] E) : E →+* E) J :=
    (mem_unitary_iff _ _ _).2 fun x y => by rw [← hh, ← hh, hγ]
  let γ' : HA (FiniteAdeleRing (𝓞 F) F) (c : E →ₐ[F] E) J :=
    ⟨_, baseChange_mem (FiniteAdeleRing (𝓞 F) F) _ J γ hγU⟩
  let γ'' : HFinIn (FiniteAdeleRing (𝓞 F) F) (c : E →ₐ[F] E) J := ⟨γ', γ, hγU, rfl⟩
  obtain ⟨t, ht, hk⟩ := hT (s⁻¹ * (γ' * g)) (hCe' _ (hCe _ hz))
  refine ⟨γ''⁻¹, s * t, Finset.mem_image₂_of_mem (hS.mem_toFinset.2 hs) ht, _, hk, ?_⟩
  change g = γ'⁻¹ * (s * t * (t⁻¹ * (s⁻¹ * (γ' * g))))
  group
end GlobalTheory.Mem.ClassFinite
