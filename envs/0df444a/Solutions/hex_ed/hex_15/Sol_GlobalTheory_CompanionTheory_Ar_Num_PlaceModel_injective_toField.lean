-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.injective_toField
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:40.361359+00:00
-- url     : https://prove2.me/submissions/342d8171-a614-47b0-9322-54f205799e89

import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Ideal.Prime

set_option autoImplicit false

theorem solution {Ω : Type} [Field Ω] {A O : Type}
    [CommRing A] [CommRing O] [Algebra A O]
    (m : Ideal A) [m.IsPrime] [IsLocalization m.primeCompl O]
    [Algebra A Ω] [Algebra O Ω] [IsScalarTower A O Ω]
    (hA : Function.Injective (algebraMap A Ω)) :
    Function.Injective (algebraMap O Ω) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := m.primeCompl) O (algebraMap O Ω)
  intro a ha
  have ha0 : a = 0 := hA (by
    simpa only [IsScalarTower.algebraMap_apply A O Ω, map_zero] using ha)
  simp only [ha0, map_zero]

