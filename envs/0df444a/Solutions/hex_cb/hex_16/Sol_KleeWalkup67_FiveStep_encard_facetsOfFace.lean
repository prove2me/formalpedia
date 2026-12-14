-- Prove2me | solution 1 for KleeWalkup67.FiveStep.encard_facetsOfFace
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:03:56.481297+00:00
-- url     : https://prove2.me/submissions/cd26e45b-79e1-4b35-8b16-8e4921842052

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_83.hex_1e.Thm_KleeWalkup67_FiveStep_facetsOfFace_Hpoly_eq
import Theorems.hex_ef.hex_e5.Thm_KleeWalkup67_FiveStep_faceOf_singleton_injective

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

/-- **The number of facets is the number of rows.**  A bounded 2-dimensional facet
presentation with `n` rows has exactly `n` facets. -/
theorem encard_facetsOfFace_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    (facetsOfFace c e (Hirsch.Hpoly c e)).encard = n := by
  classical
  have hrange : facetsOfFace c e (Hirsch.Hpoly c e)
      = Set.range (fun i : Fin n => faceOf c e {i}) := by
    rw [facetsOfFace_Hpoly_eq c e hf hb]
    ext K
    simp only [Set.mem_setOf_eq, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [hrange, ← Set.image_univ]
  have hinj : Set.InjOn (fun i : Fin n => faceOf c e {i}) (Set.univ : Set (Fin n)) :=
    (faceOf_singleton_injective c e hf hb).injOn
  rw [hinj.encard_image]
  simp

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **The number of facets is the number of rows.**  A bounded 2-dimensional facet
presentation with `n` rows has exactly `n` facets. -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    (KleeWalkup67.FiveStep.facetsOfFace c e (Hirsch.Hpoly c e)).encard = n :=
  encard_facetsOfFace_aux c e hf hb