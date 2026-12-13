-- Prove2me | solution 1 for GlobalTheory.T.fractionRing_eq_uniformiser_zpow_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:43:49.750592+00:00
-- url     : https://prove2.me/submissions/1a9dcfe9-eea6-4ee3-97f7-ea0da094f67f

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution : ∀ {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}, Irreducible ϖ → ∀ (y : FractionRing V), y ≠ 0 → ∃ (v : ℤ) (w : Vˣ), y = algebraMap V (FractionRing V) ϖ ^ v * algebraMap V (FractionRing V) (w : V) := by
  intro V _ _ _ ϖ hϖ y hy
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := V) y
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hy
  have hs' : (s : V) ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs' hϖ
  have hϖ0 : algebraMap V (FractionRing V) ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V _)).2 hϖ.ne_zero
  refine ⟨(m : ℤ) - n, u * w⁻¹, ?_⟩
  rw [hu, hw]
  simp only [map_mul, map_pow, Units.val_mul, zpow_sub₀ hϖ0, zpow_natCast]
  have hw0 : algebraMap V (FractionRing V) (w : V) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V _)).2 w.ne_zero
  have : algebraMap V (FractionRing V) ((w⁻¹ : Vˣ) : V) = (algebraMap V (FractionRing V) (w : V))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← map_mul, ← Units.val_mul]; simp
  rw [this]
  have hp : algebraMap V (FractionRing V) ϖ ^ n ≠ 0 := pow_ne_zero _ hϖ0
  field_simp
