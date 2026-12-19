-- Prove2me | solution 1 for Moise.tame_arc_2d
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:28:40.481386+00:00
-- url     : https://prove2.me/submissions/f33cddd5-294e-4015-a939-26f74bf99afd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Theorems.hex_9a.hex_e0.Thm_arc_in_plane_tame
import Theorems.hex_e0.hex_62.Thm_Moise_homeo_real_straighten_interval
set_option autoImplicit false
open Moise

theorem solution (α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hinj : Function.Injective α) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ t : Set.Icc (0 : ℝ) 1,
        h (α t) = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t.1, 0] := by
  have hemb : Topology.IsEmbedding α := hα.isClosedEmbedding hinj |>.isEmbedding
  obtain ⟨h1, hh1⟩ := arc_in_plane_tame α hemb
  set g : unitInterval → ℝ := fun t => (h1 (α t)) 0 with hg
  have hgc : Continuous g := by
    have : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
    exact this.comp (h1.continuous.comp hα)
  have hgi : Function.Injective g := by
    intro a b hab
    apply hinj
    apply h1.injective
    ext i
    fin_cases i
    · exact hab
    · simp only [Fin.mk_one]
      rw [hh1 a, hh1 b]
  obtain ⟨φ, hφ⟩ := Moise.homeo_real_straighten_interval g hgc hgi
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p => p + (φ (p 0) - p 0) • e0
      invFun := fun p => p + (φ.symm (p 0) - p 0) • e0
      left_inv := by
        intro p
        ext i
        fin_cases i <;> simp [e0]
      right_inv := by
        intro p
        ext i
        fin_cases i <;> simp [e0]
      continuous_toFun := by
        have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
        have := φ.continuous.comp h0
        fun_prop
      continuous_invFun := by
        have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := by fun_prop
        have := φ.symm.continuous.comp h0
        fun_prop }
  have key : ∀ q : EuclideanSpace ℝ (Fin 2), H q = q + (φ (q 0) - q 0) • e0 := fun q => rfl
  refine ⟨h1.trans H, fun t => ?_⟩
  have e : (h1.trans H) (α t) = H (h1 (α t)) := rfl
  rw [e, key]
  ext i
  fin_cases i
  · have := hφ t
    simp only [hg] at this
    simp [e0, this]
  · simp [e0, hh1 t]
