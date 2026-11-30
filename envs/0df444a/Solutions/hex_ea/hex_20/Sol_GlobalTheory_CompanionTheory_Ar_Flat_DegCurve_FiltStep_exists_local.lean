-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:46:06.773232+00:00
-- url     : https://prove2.me/submissions/c98673d7-e332-4a6b-a990-b69050aaca97

import Mathlib
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_f6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStep
import Theorems.hex_0c.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_apply_mem_of_mul_mem
import Theorems.hex_d9.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_coord_vanish
import Theorems.hex_fd.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_exists_coords
import Theorems.hex_7b.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_FiltStep_exists_of_mem_idealV
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_smul_mem_of_isBun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Flat.DegCurve GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  {L : C.I → AddSubgroup V} {k A : Type} [Field k] [Algebra k K] [CommRing A] [Algebra k A]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
theorem _root_.solution (τ : A →+* Module.End K V) {r : ℕ} (χ : A →ₐ[k] k) {J₁ J : Ideal A} {t : A}
    (l : A →ₗ[k] k) (hL : IsBun C L)
    (hc : ∀ (c : k) (y : V), τ (algebraMap k A c) y = algebraMap k K c • y) {i : C.I}
    (hF : FreeAt C k τ L r i)
    (hJt : ∀ a ∈ J, ∃ c : k, a - algebraMap k A c * t ∈ J₁)
    (hmt : ∀ a ∈ RingHom.ker χ, a * t ∈ J₁) (hl : ∀ a ∈ J₁, l a = 0) (hlt : l t = 1) :
    ∃ P : V →ₗ[K] V, (∀ y ∈ idealV τ J, y - τ t (P y) ∈ idealV τ J₁) ∧
      (∀ w ∈ idealV τ J₁, P w = 0) ∧
      (∀ z, P (τ t z) - z ∈ idealV τ (RingHom.ker χ)) ∧
      ∀ y ∈ L i, P y ∈ L i := by
  obtain ⟨x, Θ', hx, hΘ', hint, hspan⟩ := hF
  have hΘ := hΘ' l
  set Θ := Θ' l with hΘdef
  have hW1 : ∀ s, ∀ w ∈ idealV τ J₁, Θ s w = 0 := fun s w hw =>
    coord_vanish τ x Θ l hΘ hspan hl s hw
  let P : V →ₗ[K] V := ∑ s, (Θ s).smulRight (x s)
  have hPa : ∀ y, P y = ∑ s, Θ s y • x s := fun y => by
    simp [P, LinearMap.sum_apply]
  have hΘT : ∀ s s', Θ s (τ t (x s')) = if s = s' then 1 else 0 := fun s s' => by
    rw [hΘ, hlt, map_one]
  have hP0 : ∀ w ∈ idealV τ J₁, P w = 0 := fun w hw => by
    rw [hPa]
    exact Finset.sum_eq_zero fun s _ => by rw [hW1 s w hw, zero_smul]

  have hPc : ∀ (d : Fin r → K) (y : V), y - ∑ s, d s • τ t (x s) ∈ idealV τ J₁ →
      P y = ∑ s, d s • x s := fun d y hy => by
    have h1 : ∀ s, Θ s y = d s := fun s => by
      have h2 := hW1 s _ hy
      rw [map_sub, map_sum, sub_eq_zero] at h2
      rw [h2]
      simp [hΘT]
    rw [hPa]
    exact Finset.sum_congr rfl fun s _ => by rw [h1 s]
  have hT : ∀ z, ∃ d : Fin r → K, z - ∑ s, d s • x s ∈ idealV τ (RingHom.ker χ) ∧
      τ t z - ∑ s, d s • τ t (x s) ∈ idealV τ J₁ := fun z => by
    obtain ⟨d, hd⟩ := exists_coords τ x χ hc hspan z
    refine ⟨d, hd, ?_⟩
    have := apply_mem_of_mul_mem τ hmt hd
    simpa [map_sub, map_sum] using this
  have hPT : ∀ z, P (τ t z) - z ∈ idealV τ (RingHom.ker χ) := fun z => by
    obtain ⟨d, h1, h2⟩ := hT z
    rw [hPc d _ h2, ← neg_sub]
    exact neg_mem h1
  refine ⟨P, fun y hy => ?_, hP0, hPT, fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ := exists_of_mem_idealV τ hc hJt hy
    obtain ⟨d, -, h2⟩ := hT z
    have h3 : y - ∑ s, d s • τ t (x s) ∈ idealV τ J₁ := by
      have := add_mem hz h2
      simpa using this
    rw [hPc d _ h3]
    simpa [map_sum] using h3
  · rw [hPa]
    exact sum_mem fun s _ => smul_mem_of_isBun C hL i (hint l s y hy) (hx s)
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.FiltStep
