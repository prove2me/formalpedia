-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.locallyConstant_comap_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:47.763912+00:00
-- url     : https://prove2.me/submissions/d4de955e-83a7-40ea-bd97-c3bf77638fca

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.locallyConstant_comap_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale.Embed

section LC

variable {R R' : Type*} [CommRing R] [CommRing R'] {M : Type*} [AddCommGroup M]

/-- An injective ring map induces an injection on locally constant functions -/
theorem _root_.solution (φ : R →+* R') (hφ : Function.Injective φ) :
    Function.Injective fun F : LocallyConstant (PrimeSpectrum R) M ↦
      F.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩ := by
  intro F₁ F₂ h
  by_contra hne
  have : ∃ P, F₁ P ≠ F₂ P := by
    by_contra h'
    push Not at h'
    exact hne (LocallyConstant.ext h')
  obtain ⟨P, hP⟩ := this
  let G := F₁ - F₂
  have hG : G.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩ = 0 := by
    simp only [G]
    rw [← LocallyConstant.comapAddMonoidHom_apply, map_sub, LocallyConstant.comapAddMonoidHom_apply,
      LocallyConstant.comapAddMonoidHom_apply]
    exact sub_eq_zero.2 h
  have hcl : IsClopen (G ⁻¹' {G P}) := G.isLocallyConstant.isClopen_fiber _
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.isClopen_iff.1 hcl
  have hφe : IsNilpotent (φ e) := by
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
    ext Q
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false,
      SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hQ
    have hmem : PrimeSpectrum.comap φ Q ∈ (PrimeSpectrum.basicOpen e : Set _) := hQ
    rw [← hs] at hmem
    have h0 := congrArg (fun F ↦ F Q) hG
    simp only [LocallyConstant.coe_comap_apply, LocallyConstant.coe_zero, Pi.zero_apply] at h0
    have : G P = 0 := (hmem.symm.trans (by exact h0))
    exact hP (sub_eq_zero.1 this)
  have hφe0 : φ e = 0 := (he.map φ).eq_zero_of_isNilpotent hφe
  have he0 : e = 0 := hφ (hφe0.trans (map_zero φ).symm)
  have hPmem : P ∈ (PrimeSpectrum.basicOpen e : Set _) := by
    rw [← hs]
    rfl
  rw [he0] at hPmem
  simp at hPmem

end LC

end WeilConjectures.Etale.Embed

end
