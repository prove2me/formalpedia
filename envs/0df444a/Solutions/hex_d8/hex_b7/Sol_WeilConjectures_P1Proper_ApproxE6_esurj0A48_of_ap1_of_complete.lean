-- Prove2me | solution 1 for WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_ap1_of_complete
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:05.985344+00:00
-- url     : https://prove2.me/submissions/dc8af9d6-1f87-4b72-a560-bac751ecdfb0

import Mathlib
import Definitions.hex_6b.hex_9d.Def_WeilConjectures_P1Proper_ApproxE6
import Theorems.hex_6d.hex_5a.Thm_WeilConjectures_P1Proper_LimitDescent_exists_finiteEtale_descent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.ApproxE6.esurj0A48_of_ap1_of_complete`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

variable (A : Type u) [CommRing A] [IsLocalRing A]

variable {A}

variable (A)

variable {A}

/-- Order-one approximation and the complete case give the extension property -/
theorem _root_.solution [IsNoetherianRing A]
    (hAP : AP₁Ideal A (maximalIdeal A)) (hC : CompleteCaseHyp A) : ESurj0A48 A := by
  intro X f hf U₀ q₀ hq₀f hq₀e
  obtain ⟨U', G, j, hGf, hGe, sqj⟩ := hC X f hf U₀ q₀ hq₀f hq₀e
  obtain ⟨C, _, _, hCft, τ, X_C, pC, sC, hXC, ρ, U_C, gC, π, hρp, hρs, hgf, hge, sqπ⟩ :=
    exists_finiteEtale_descent f (IsPullback.of_hasPullback f (ιhat A)) G
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp hCft
  obtain ⟨σ, hσ⟩ := hAP C τ

  have hμ : 𝟙 X ≫ f = (f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A C)) := by
    have e : σ.toRingHom.comp (algebraMap A C) = RingHom.id A := σ.comp_algebraMap
    rw [Category.assoc, specMap_comp_specMap, e]
    simp
  obtain ⟨μ, hμp, hμs⟩ : ∃ μ : X ⟶ X_C, μ ≫ pC = 𝟙 X ∧
      μ ≫ sC = f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
    ⟨hXC.lift _ _ hμ, hXC.lift_fst _ _ _, hXC.lift_snd _ _ _⟩

  have hκ : (residue A).comp σ.toRingHom = (evκ A).comp τ.toRingHom :=
    RingHom.ext fun x ↦ AlgHom.congr_fun hσ x
  have hcomm : fibreToHat f ≫ ρ = fibreι f ≫ μ := by
    apply hXC.hom_ext
    · rw [Category.assoc, hρp, Category.assoc, hμp, Category.comp_id]
      exact pullback.lift_fst _ _ _
    · simp only [Category.assoc, hρs, hμs]
      rw [← Category.assoc (fibreι f), fibreι, pullback.condition, ← Category.assoc (fibreToHat f),
        fibreToHat, pullback.lift_snd]
      simp only [Category.assoc, specMap_comp_specMap, hκ]

  have sqBig : IsPullback (j ≫ π) q₀ gC (fibreι f ≫ μ) := by
    rw [← hcomm]
    exact sqj.paste_horiz sqπ
  have hl : (j ≫ π) ≫ gC = (q₀ ≫ fibreι f) ≫ μ := by
    rw [sqBig.w, Category.assoc]
  have sqU : IsPullback (pullback.lift (j ≫ π) (q₀ ≫ fibreι f) hl) q₀
      (pullback.snd gC μ) (fibreι f) :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact sqBig) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback gC μ)
  exact ⟨pullback gC μ, pullback.snd gC μ, inferInstance, inferInstance, sqU.isoPullback.symm,
    sqU.isoPullback_inv_snd⟩

end WeilConjectures.P1Proper.ApproxE6
end

end
