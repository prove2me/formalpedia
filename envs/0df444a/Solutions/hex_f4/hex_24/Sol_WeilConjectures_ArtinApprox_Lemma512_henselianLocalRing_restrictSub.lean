-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.henselianLocalRing_restrictSub
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:08.593501+00:00
-- url     : https://prove2.me/submissions/2d41399c-4459-4a27-8ec9-80ee56c03794

import Mathlib
import Definitions.hex_0a.hex_83.Def_WeilConjectures_ArtinApprox_Lemma512RestrictHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.henselianLocalRing_restrictSub`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open MvPowerSeries IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K] {n : ℕ}

section Local

variable {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)} [hR : HenselianLocalRing R]

/-- The restriction of a henselian subalgebra is henselian -/
theorem _root_.solution
    (hmax : ∀ x : R, x ∈ @maximalIdeal R _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0) :
    HenselianLocalRing (restrictSub R) := by
  let _ := isLocalRing_restrictSub hmax
  refine { is_henselian := fun f hf a₀ h₁ h₂ ↦ ?_ }
  rw [mem_maximalIdeal_restrictSub_iff hmax] at h₁
  set val := (restrictSub R).val

  have hev : ∀ (p : Polynomial (restrictSub R)) (z : restrictSub R),
      (p.map val.toRingHom).eval (z : MvPowerSeries (Fin n) K) =
        ((p.eval z : restrictSub R) : MvPowerSeries (Fin n) K) := by
    intro p z
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply val.toRingHom z
  obtain ⟨c, hc, hca⟩ := HenselianLocalRing.is_henselian (f.map val.toRingHom) (hf.map _)
    (a₀ : MvPowerSeries (Fin n) K)
    (by rw [hev, mem_maximalIdeal_mvPowerSeries_iff]; exact h₁)
    (by rw [Polynomial.derivative_map, hev]; exact h₂.map val)
  rw [mem_maximalIdeal_mvPowerSeries_iff, map_sub, sub_eq_zero] at hca

  set ι := restrictSubToSub R
  have hevι : ∀ (p : Polynomial (restrictSub R)) (z : restrictSub R),
      (p.map ι.toRingHom).eval (ι z) = ι (p.eval z) := by
    intro p z
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply ι.toRingHom z
  obtain ⟨b, hb, hba⟩ := hR.is_henselian (f.map ι.toRingHom) (hf.map _) (ι a₀)
    (by
      rw [hevι, hmax, coe_restrictSubToSub, constantCoeff_incl]
      exact h₁)
    (by rw [Polynomial.derivative_map, hevι]; exact h₂.map ι)
  rw [hmax, Subalgebra.coe_sub, map_sub, sub_eq_zero, coe_restrictSubToSub,
    constantCoeff_incl] at hba

  set j : restrictSub R →+* MvPowerSeries (Fin (n + 1)) K := (incl K n).comp val.toRingHom
  have hjR : j = R.val.toRingHom.comp ι.toRingHom := rfl
  have hjv : j = (incl K n).comp val.toRingHom := rfl
  have hroot_b : (f.map j).IsRoot (b : MvPowerSeries (Fin (n + 1)) K) := by
    rw [hjR, ← Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply R.val.toRingHom b).trans (by rw [hb.eq_zero, map_zero])
  have hroot_c : (f.map j).IsRoot (incl K n c) := by
    rw [hjv, ← Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map,
      Polynomial.eval₂_at_apply (incl K n) c, hc.eq_zero, map_zero]
  have hder : IsUnit ((f.map j).derivative.eval (b : MvPowerSeries (Fin (n + 1)) K)) := by
    have hu : IsUnit ((f.map j).derivative.eval (incl K n (a₀ : MvPowerSeries (Fin n) K))) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map,
        show incl K n (a₀ : MvPowerSeries (Fin n) K) = j a₀ from rfl,
        Polynomial.eval₂_at_apply]
      exact h₂.map j
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hu ⊢
    have hdvd := Polynomial.sub_dvd_eval_sub (b : MvPowerSeries (Fin (n + 1)) K)
      (incl K n (a₀ : MvPowerSeries (Fin n) K)) (f.map j).derivative
    obtain ⟨q, hq⟩ := hdvd
    have hq' := congrArg constantCoeff hq
    rw [map_sub, map_mul, map_sub, hba, constantCoeff_incl, sub_self, zero_mul,
      sub_eq_zero] at hq'
    rwa [hq']
  have heq := eq_of_isRoot_of_constantCoeff_eq (f.map j) (hf.map _) hroot_b hroot_c
    (by rw [hba, constantCoeff_incl, hca]) hder
  have hcR : c ∈ restrictSub R := by
    rw [mem_restrictSub, ← heq]
    exact b.2
  refine ⟨⟨c, hcR⟩, ?_, ?_⟩
  · apply Subtype.val_injective
    have := hev f ⟨c, hcR⟩
    rw [Polynomial.IsRoot.def] at hc
    simp only at this
    rw [← this, hc, ZeroMemClass.coe_zero]
  · rw [mem_maximalIdeal_restrictSub_iff hmax, Subalgebra.coe_sub, map_sub, sub_eq_zero]
    exact hca

end Local

end WeilConjectures.ArtinApprox.Lemma512
end

end
