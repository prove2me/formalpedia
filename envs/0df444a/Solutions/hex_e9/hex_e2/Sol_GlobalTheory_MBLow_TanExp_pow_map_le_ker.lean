-- Prove2me | solution 1 for GlobalTheory.MBLow.TanExp.pow_map_le_ker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:31:26.57184+00:00
-- url     : https://prove2.me/submissions/3a76caeb-9024-4131-839e-6929e19bc484

import Mathlib
set_option autoImplicit false

theorem solution (V : Type) [CommRing V] (m : Ideal V) (e : ℕ) :
    (m.map (algebraMap V (DualNumber V))) ^ (e + 1) ≤
      RingHom.ker ((Ideal.Quotient.mk (m ^ (e + 1))).comp (TrivSqZeroExt.fstHom V V V).toRingHom) := by
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker]
  simp only [RingHom.comp_apply]
  have : (TrivSqZeroExt.fstHom V V V).toRingHom (algebraMap V (DualNumber V) x) = x := by
    simp [TrivSqZeroExt.fstHom]
  rw [this, Ideal.Quotient.eq_zero_iff_mem]
  exact hx
