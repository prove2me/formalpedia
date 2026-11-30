-- Prove2me | solution 1 for LevelTowerAlt.exists_smul_mem_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:15.506994+00:00
-- url     : https://prove2.me/submissions/bad57c9a-abff-4431-a6cc-15552c6f2cf1

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
import Theorems.hex_d8.hex_12.Thm_LevelTowerAlt_mem_eigSp_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct
namespace LevelTowerAlt
theorem _root_.solution {R M O ι : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [CommRing O]
    (ρ : O →+* Module.End R M) (σ : ι → (O →+* R)) (s : ι) (N : Submodule R M) (hN : N ≤ eigSp ρ (σ s))
    (T : Finset ι) (hT : ∀ t ∈ T, σ t ≠ σ s) :
    ∀ y ∈ eigSp ρ (σ s), y ∈ N ⊔ ⨆ t ∈ T, eigSp ρ (σ t) → ∃ d : R, d ≠ 0 ∧ d • y ∈ N := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro y _ hy
    refine ⟨1, one_ne_zero, ?_⟩
    simpa using hy
  | insert t T ht ih =>
    intro y hy hy'
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 (hT t (Finset.mem_insert_self _ _))
    let φ : M →ₗ[R] M := ρ a - σ t a • LinearMap.id
    have hφ : ∀ u, ∀ z ∈ eigSp ρ (σ u), φ z = (σ u a - σ t a) • z := fun u z hz => by
      change ρ a z - σ t a • z = _
      rw [(mem_eigSp_iff _ _ _).1 hz a, sub_smul]
    have hle : N ⊔ ⨆ u ∈ insert t T, eigSp ρ (σ u) ≤ (N ⊔ ⨆ u ∈ T, eigSp ρ (σ u)).comap φ := by
      refine sup_le (fun z hz => ?_) (iSup₂_le fun u hu z hz => ?_)
      · rw [Submodule.mem_comap, hφ s z (hN hz)]
        exact Submodule.mem_sup_left (N.smul_mem _ hz)
      · rw [Submodule.mem_comap, hφ u z hz]
        rcases Finset.mem_insert.1 hu with rfl | hu
        · rw [sub_self, zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem hu hz)))
    have h1 := hle hy'
    rw [Submodule.mem_comap, hφ s y hy] at h1
    obtain ⟨d, hd, h2⟩ := ih (fun u hu => hT u (Finset.mem_insert_of_mem hu)) _ (Submodule.smul_mem _ _ hy) h1
    exact ⟨d * (σ s a - σ t a), mul_ne_zero hd (sub_ne_zero.2 ha.symm), by rwa [mul_smul]⟩
end LevelTowerAlt
