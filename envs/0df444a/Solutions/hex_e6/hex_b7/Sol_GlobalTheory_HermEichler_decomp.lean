-- Prove2me | solution 1 for GlobalTheory.HermEichler.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:19:23.971198+00:00
-- url     : https://prove2.me/submissions/1bc63c0e-adc3-4b9a-94d7-b06f414d5d8d

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_HermEichler_hf_add_left
import Theorems.hex_95.hex_31.Thm_GlobalTheory_HermEichler_hf_smul_left
import Theorems.hex_74.hex_3d.Thm_GlobalTheory_HermEichler_hf_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
namespace GlobalTheory.HermEichler
theorem _root_.solution {K : Type} [Field K] {c : K →+* K} {n m : ℕ} {J : Matrix (Fin n) (Fin n) K} {x y : Fin n → K}
    {ι : Matrix (Fin n) (Fin m) K} (hn : m + 2 = n) (hxy : hf c J x y = 1) (hyx : hf c J y x = 1) (hxx : hf c J x x = 0)
    (hyy : hf c J y y = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (hιy : ∀ z, hf c J (ι *ᵥ z) y = 0)
    (hinj : Function.Injective ι.mulVec) (t : Fin n → K) : ∃ (s r : K) (z : Fin m → K), t = s • x + ι *ᵥ z + r • y := by
  let L : (Fin m → K) × (K × K) →ₗ[K] (Fin n → K) :=
    LinearMap.coprod (Matrix.mulVecLin ι) (LinearMap.coprod ((LinearMap.id : K →ₗ[K] K).smulRight x)
      ((LinearMap.id : K →ₗ[K] K).smulRight y))
  have hL : ∀ p : (Fin m → K) × (K × K), L p = ι *ᵥ p.1 + (p.2.1 • x + p.2.2 • y) := fun p => by
    simp [L]
  have hinjL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, s, r⟩ h
    rw [hL] at h
    have h1 := congrArg (fun w => hf c J w y) h
    have h2 := congrArg (fun w => hf c J w x) h
    simp only [hf_add_left, hf_smul_left, hιx, hιy, hxy, hyx, hxx, hyy, hf_zero_left] at h1 h2
    have hs : s = 0 := by linear_combination h1
    have hr : r = 0 := by linear_combination h2
    subst hs hr
    have hz : ι *ᵥ z = ι *ᵥ 0 := by simpa using h
    rw [hinj hz]; rfl
  have hfr : Module.finrank K ((Fin m → K) × (K × K)) = Module.finrank K (Fin n → K) := by
    simp [Module.finrank_prod, ← hn]
  obtain ⟨⟨z, s, r⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinjL t
  refine ⟨s, r, z, ?_⟩
  rw [← h, hL]; abel
end GlobalTheory.HermEichler
