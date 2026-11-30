-- Prove2me | solution 1 for GlobalTheory.AffineIdealGlue.glueIdeal_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:31.258863+00:00
-- url     : https://prove2.me/submissions/527e713e-ffbd-4d74-97b8-9200e57f44ed

import Mathlib
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatible
import Theorems.hex_50.hex_4c.Thm_GlobalTheory_AffineIdealGlue_res_res
import Theorems.hex_e5.hex_35.Thm_GlobalTheory_AffineIdealGlue_mem_glueIdeal
import Theorems.hex_3d.hex_22.Thm_GlobalTheory_AffineIdealGlue_exists_pow_mul_mem_glueIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.AffineIdealGlue
variable {X : Scheme.{0}}
variable {𝒜 : Set X.affineOpens} {k : ∀ W : X.affineOpens, Ideal Γ(X, W)}
  (hk : ∀ W ∈ 𝒜, ∀ (W' : X.affineOpens) (h : W' ≤ W),
    (k W).map (X.presheaf.map (homOfLE h).op).hom = k W')
include hk
namespace GlobalTheory.AffineIdealGlue
theorem _root_.solution (h𝒜 : ∀ W ∈ 𝒜, ∀ W' : X.affineOpens, W' ≤ W → W' ∈ 𝒜)
    (hcov : ∀ x : X, ∃ W ∈ 𝒜, x ∈ W.1) (U : X.affineOpens) (f : Γ(X, U)) :
    (glueIdeal 𝒜 k U).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
      glueIdeal 𝒜 k (X.affineBasicOpen f) := by
  haveI := U.2.isLocalization_basicOpen f
  have halg : ∀ y, algebraMap Γ(X, U) Γ(X, X.basicOpen f) y =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom y := fun _ => rfl
  apply le_antisymm
  · refine Ideal.map_le_of_le_comap ?_
    intro s hs
    have key : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom s ∈
        glueIdeal 𝒜 k (X.affineBasicOpen f) := by
      refine mem_glueIdeal.2 fun W hW hWf => ?_
      erw [res_res]
      exact mem_glueIdeal.1 hs W hW _
    exact key
  · intro t ht
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) t
    have hspec := IsLocalization.mk'_spec Γ(X, X.basicOpen f) a
      (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    simp only at hspec
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_glueIdeal hk h𝒜 hcov U f a (by
      intro W hW hWf
      have e := res_res (X.basicOpen_le f) hWf a
      rw [← e, ← halg, ← hspec, map_mul]
      exact Ideal.mul_mem_right _ _ (mem_glueIdeal.1 ht W hW hWf))
    show _ ∈ Ideal.map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) (glueIdeal 𝒜 k U)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)]
    refine ⟨⟨⟨f ^ m * a, hm⟩, ⟨f ^ (m + n), m + n, rfl⟩⟩, ?_⟩
    simp only
    rw [pow_add, map_mul, map_mul]
    linear_combination (algebraMap Γ(X, U) Γ(X, X.basicOpen f) (f ^ m)) * hspec
end GlobalTheory.AffineIdealGlue
