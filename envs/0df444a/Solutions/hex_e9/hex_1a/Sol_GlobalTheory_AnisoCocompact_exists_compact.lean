-- Prove2me | solution 1 for GlobalTheory.AnisoCocompact.exists_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:47:15.135212+00:00
-- url     : https://prove2.me/submissions/3b82a1bd-df65-4595-8f13-2e339e724474

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_41.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedTriangularBounded
import Theorems.hex_23.hex_9e.Thm_GlobalTheory_AnisoCocompact_exists_finite_part
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_AnisoCocompact_exists_real_part
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_14.hex_9e.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact_mul
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_Mem_AnisoQuotient_exists_finite_part
import Theorems.hex_7d.hex_c4.Thm_GlobalTheory_Mem_AnisoQuotient_exists_real_part
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
import Theorems.hex_e8.hex_b7.Thm_GlobalTheory_Mem_VolExists_exists_compact_adele
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_81.hex_d2.Thm_GlobalTheory_RealWeil_exists_hom
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_StabCompact_exists_compact_adele
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_ce.hex_a6.Thm_GlobalTheory_VolHeckeCompare_exists_finite_part
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_VolPairExists_exists_hom
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit
open GlobalTheory GlobalTheory.AnisoCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AnisoCocompact
theorem _root_.solution (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J) (han : ∀ x, x ≠ 0 → Formalism.UG.hform (σ : E →+* E) J x x ≠ 0) :
    ∃ K : Set (HA (AF F) σ J), IsCompact K ∧ ∀ g, ∃ γ ∈ ratQ σ J, ∃ k ∈ K, g = γ * k := by
  haveI := hcm.1
  let τ : InfinitePlace E → (E →+* ℂ) := fun w => w.embedding
  have hτ : GlobalTheory.Mem.Vol.IsCMFam τ := by
    have : (fun w => InfinitePlace.mk (τ w)) = id := funext fun w => InfinitePlace.mk_embedding w
    unfold GlobalTheory.Mem.Vol.IsCMFam; rw [this]; exact Function.bijective_id
  choose θ hθ1 hθ2 using fun ρ => GlobalTheory.InfAdeleCM.exists_hom (F := F) (τ ρ)
  have hθ : ∀ ρ, Formalism.MainNotions.StandardLattice.IsInfEmb (τ ρ) (θ ρ) := fun ρ => ⟨hθ1 ρ, hθ2 ρ⟩
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI : IsTopologicalGroup (HA (AF F) σ J) := inferInstanceAs (IsTopologicalGroup (HR (AF F) σ J))
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  obtain ⟨C₁, hC₁, H₁⟩ := exists_finite_part σ hcm J hJ
  obtain ⟨R, 𝓒, h𝓒, H₂⟩ := exists_real_part σ hcm J hJ.2 han hτ hθ
  obtain ⟨C₂, hC₂, hCe₂⟩ := GlobalTheory.Mem.VolExists.exists_compact_adele hcm hτ hθ R C₁ hC₁
  obtain ⟨C₃, hC₃, hCe₃⟩ := GlobalTheory.Mem.AnisoQuotient.exists_compact_mul ((hC₂.insert 0).insert 1)
    (h𝓒.image fun N => N.map (inclR (F := F) (AF F)))
  obtain ⟨K, hK, hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (AF F) σ J hJ.2 C₃ hC₃
  refine ⟨K⁻¹, hK.inv, fun g => ?_⟩
  obtain ⟨γ, hγ, h₁⟩ := H₁ g⁻¹
  obtain ⟨u, hu, B, N, hN, hum, hBi, hBR⟩ := H₂ (g⁻¹ * γ)
  refine ⟨γ * u, mul_mem hγ hu, (g⁻¹ * γ * u)⁻¹, Set.inv_mem_inv.2 (hKe _ fun a b => ?_), by group⟩
  have e : matA (g⁻¹ * γ * u) = matA (g⁻¹ * γ) * B.map (inclR (F := F) (AF F)) *
      N.map (inclR (F := F) (AF F)) * 1 := by
    rw [show matA (g⁻¹ * γ * u) = matA (g⁻¹ * γ) * matA u from rfl, hum, Matrix.map_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  change matA (g⁻¹ * γ * u) a b ∈ C₃
  rw [e]
  refine hCe₃ _ ⟨N, hN, rfl⟩ _ _ (fun a b => Or.inr (Or.inr (hCe₂ _ (h₁ B hBi a b) (hBR a b)))) (fun a b => ?_) a b
  rw [Matrix.one_apply]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
end GlobalTheory.AnisoCocompact
