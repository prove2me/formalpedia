-- Prove2me | solution 1 for DecompCommonAgency.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:13.58238+00:00
-- url     : https://prove2.me/submissions/e43ecad8-0d38-4d99-9552-b8fe149e0345

import Mathlib
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt

open DecompCommonAgency MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem solution :
    (∀ {J : Type uJ} [Finite J] [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → (∀ j, ContDiffOn ℝ 1 (f j) (Icc a b)) →
      IsPointwiseMax f g a b →
      EnvelopeRegularity g a b ∧
      ((∀ j, MonotoneOn (f j) (Icc a b)) → MonotoneOn g (Icc a b))) ∧
    (∀ {J : Type uJ} [Nonempty J] (a b : ℝ)
        (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → EquiLipschitzOn f a b →
      (∀ x ∈ Icc a b, IsLUB ((fun j => f j x) '' Set.univ) (g x)) →
      EnvelopeRegularity g a b ∧
      ((∀ j, MonotoneOn (f j) (Icc a b)) → MonotoneOn g (Icc a b))) := by
  classical
  suffices general : ∀ {J : Type uJ} [Nonempty J] (a b : ℝ)
      (f : J → ℝ → ℝ) (g : ℝ → ℝ),
      a ≤ b → EquiLipschitzOn f a b →
      (∀ x ∈ Icc a b, IsLUB ((fun j => f j x) '' Set.univ) (g x)) →
      EnvelopeRegularity g a b ∧
      ((∀ j, MonotoneOn (f j) (Icc a b)) → MonotoneOn g (Icc a b)) by
    refine ⟨?_, general⟩
    intro J hfint hn a b f g hab hf hg
    letI := Fintype.ofFinite J
    choose K hK using fun j => (hf j).exists_lipschitzOnWith one_ne_zero
      (convex_Icc a b) isCompact_Icc
    apply general a b f g hab
    · refine ⟨Finset.univ.sup K, fun j => ?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hle : K j ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ j)
      exact (hK j |>.dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) dist_nonneg)
    · intro x hx
      obtain ⟨j, he, hmax⟩ := hg x hx
      refine ⟨?_, fun _ hu => hu ⟨j, mem_univ j, he.symm⟩⟩
      rintro _ ⟨k, _, rfl⟩
      exact hmax k
  intro J hn a b f g hab hl hg
  obtain ⟨K, hK⟩ := hl
  have bound (x : ℝ) (hx : x ∈ Icc a b) (j : J) : f j x ≤ g x :=
    (hg x hx).1 ⟨j, mem_univ j, rfl⟩
  have diff (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
      g x - g y ≤ (K : ℝ) * dist x y := by
    rw [sub_le_iff_le_add]
    apply (hg x hx).2
    rintro _ ⟨j, _, rfl⟩
    have hd := (hK j).dist_le_mul x hx y hy
    rw [Real.dist_eq] at hd
    linarith [bound y hy j, le_abs_self (f j x - f j y)]
  have hgl : LipschitzOnWith K g (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, abs_le]
    have h := diff y hy x hx
    rw [dist_comm] at h
    exact ⟨by linarith, diff x hx y hy⟩
  have hac := hgl.absolutelyContinuousOnInterval
  have hi : IntegrableOn (deriv g) (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hac.intervalIntegrable_deriv
  refine ⟨⟨hac, fun x => |deriv g x|, hi.abs, fun _ _ => abs_nonneg _,
    Eventually.of_forall fun _ => le_rfl⟩, ?_⟩
  intro hm x hx y hy hxy
  apply (hg x hx).2
  rintro _ ⟨j, _, rfl⟩
  exact (hm j hx hy hxy).trans (bound y hy j)
