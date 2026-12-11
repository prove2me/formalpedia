-- Prove2me | solution 1 for Mata2024.Bridges.rawDyadicPolicyValidity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:36.001915+00:00
-- url     : https://prove2.me/submissions/baa6a0a3-7186-4ec5-a59a-603f6858a737

import Theorems.hex_a8.hex_d0.Thm_Mata2024_Bridges_rawDyadicRegulatorRegularization
import Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (A B X : ℝ≥0→U→ℝ) (x : U→ℝ)
    (hA : ∀ t, Measurable (A t)) (hB : ∀ t, Measurable (B t))
    (hX : ∀ t, Measurable (X t)) (hx : Measurable x) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    let e (z : ℕ×ℕ) := d z.1 z.2
    let L (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
    let R (z : ℝ≥0×U) := limUnder atTop (fun n => B (d n (C n z.1)) z.2)
    let K : Set U := {u |
      (∀ k l, e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u) ∧
        ∀ k, 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x u+X (e k) u-A (e k) u+B (e k) u}
    MeasurableSet K ∧
    ∀ u ∈ K, (∀ t, ContinuousWithinAt (fun s => X s u) (Ici t) t) →
      Monotone (fun t => L (t,u)) ∧ Monotone (fun t => R (t,u)) ∧
      0 ≤ L (0,u) ∧ 0 ≤ R (0,u) ∧
      (∀ t, ContinuousWithinAt (fun s => L (s,u)) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => R (s,u)) (Ici t) t) ∧
      ∀ t, 0 ≤ x u+X t u-L (t,u)+R (t,u) := by
  dsimp only
  let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
  let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
  let e (z : ℕ×ℕ) := d z.1 z.2
  let D := range e
  let L (z : ℝ≥0×U) := limUnder atTop (fun n => A (d n (C n z.1)) z.2)
  let R (z : ℝ≥0×U) := limUnder atTop (fun n => B (d n (C n z.1)) z.2)
  let K : Set U := {u |
    (∀ k l : ℕ×ℕ, e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u) ∧
      ∀ k : ℕ×ℕ, 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x u+X (e k) u-A (e k) u+B (e k) u}
  have hmK : MeasurableSet K := by
    let KM (k l : ℕ×ℕ) := {u | e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u}
    let KN (k : ℕ×ℕ) := {u | 0 ≤ A (e k) u ∧ 0 ≤ B (e k) u ∧ 0 ≤ x u+X (e k) u-A (e k) u+B (e k) u}
    have hmM (k l : ℕ×ℕ) : MeasurableSet (KM k l) := by
      by_cases h : e k ≤ e l
      · change MeasurableSet {u | e k ≤ e l → A (e k) u ≤ A (e l) u ∧ B (e k) u ≤ B (e l) u}
        have R : MeasurableSet ({u | A (e k) u ≤ A (e l) u} ∩ {u | B (e k) u ≤ B (e l) u}) :=
          (measurableSet_le (hA (e k)) (hA (e l))).inter (measurableSet_le (hB (e k)) (hB (e l)))
        exact R.congr (by ext u; simp [h])
      · simp [KM,h]
    have hmN (k : ℕ×ℕ) : MeasurableSet (KN k) :=
      (measurableSet_le measurable_const (hA (e k))).inter
        ((measurableSet_le measurable_const (hB (e k))).inter
          (measurableSet_le measurable_const (((hx.add (hX (e k))).sub (hA (e k))).add (hB (e k)))))
    exact ((MeasurableSet.iInter (fun k => MeasurableSet.iInter (hmM k))).inter (MeasurableSet.iInter hmN)).congr
      (by ext u; simp [K,KM,KN])
  refine ⟨hmK,?_⟩
  intro u hu hC
  have hMonA : MonotoneOn (fun t => A t u) D := by
    rintro a ⟨k,rfl⟩ b ⟨j,rfl⟩ h
    exact (hu.1 k j h).1
  have hMonB : MonotoneOn (fun t => B t u) D := by
    rintro a ⟨k,rfl⟩ b ⟨j,rfl⟩ h
    exact (hu.1 k j h).2
  have hAz : ∀ t ∈ D, 0 ≤ A t u := by rintro _ ⟨k,rfl⟩; exact (hu.2 k).1
  have hBz : ∀ t ∈ D, 0 ≤ B t u := by rintro _ ⟨k,rfl⟩; exact (hu.2 k).2.1
  have hLa := (Mata2024.Bridges.rawDyadicRegulatorRegularization A hA).2.1 u hMonA hAz
  have hRa := (Mata2024.Bridges.rawDyadicRegulatorRegularization B hB).2.1 u hMonB hBz
  refine ⟨hLa.1,hRa.1,hLa.2.1,hRa.2.1,hLa.2.2.1,hRa.2.2.1,?_⟩
  intro t
  have hh := (Mata2024.Bridges.strictDyadicApproximants).2 t
  have hXt : Tendsto (fun n => X (d n (C n t)) u) atTop (𝓝 (X t u)) :=
    (hC t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hh.2,Eventually.of_forall (fun n => (hh.1 n).le)⟩)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (((tendsto_const_nhds.add hXt).sub (hLa.2.2.2 t)).add (hRa.2.2.2 t))
    (Eventually.of_forall (fun n => (hu.2 (n,C n t)).2.2))
