-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.clock_finite_of_stopped_density_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T19:49:41.844678+00:00
-- url     : https://prove2.me/submissions/7d3df02a-84f1-4621-9bc3-b21c5a2e24d4

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

private theorem stopped_density_exhaustion
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    (D : Ω → ℝ≥0∞) (hD : Measurable D)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (A : Set Ω) (hA : MeasurableSet A)
    (hSlice : ∀ n, Q (A ∩ S n) = ∫⁻ w in A ∩ S n, D w ∂P) :
    Q (A ∩ ⋃ n, S n) = ∫⁻ w in A ∩ ⋃ n, S n, D w ∂P := by
  let T := fun n : ℕ => A ∩ S n
  have ht : Monotone T := fun i j hij _ h => ⟨h.1,hSo hij h.2⟩
  have he : (⋃ n, T n) = A ∩ ⋃ n, S n := by
    ext w
    simp only [T, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨n,ha,hn⟩ => ⟨ha,n,hn⟩,fun ⟨ha,n,hn⟩ => ⟨n,ha,hn⟩⟩
  have hm (n) : MeasurableSet (T n) := hA.inter (hSm n)
  rw [← withDensity_apply D (hA.inter (MeasurableSet.iUnion hSm)), ← he,
    ht.measure_iUnion, ht.measure_iUnion]
  congr 1
  funext n
  exact (hSlice n).trans (withDensity_apply D (hm n)).symm

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Ω → ℝ≥0∞) (hD : Measurable D) (hMass : (∫⁻ w, D w ∂P) = 1)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0)
    (hSlice : ∀ n, Q (S n) = ∫⁻ w in S n, D w ∂P) :
    ∀ᵐ w ∂Q, w ∈ ⋃ n, S n := by
  have hU : MeasurableSet (⋃ n, S n) := MeasurableSet.iUnion hSm
  have h1 := stopped_density_exhaustion P Q D hD S hSm hSo univ MeasurableSet.univ
    (fun n => by simpa only [univ_inter] using hSlice n)
  rw [univ_inter] at h1
  have hEq := lintegral_add_compl (μ := P) D hU
  rw [lintegral_congr_ae hZero, lintegral_zero, add_zero, hMass] at hEq
  rw [ae_iff, show {w | w ∉ ⋃ n, S n} = (⋃ n, S n)ᶜ from rfl,
    measure_compl hU (measure_ne_top _ _), h1, hEq, measure_univ, tsub_self]
