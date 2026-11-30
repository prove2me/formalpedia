-- Prove2me | solution 1 for Metric.le_measure_of_isSeparated
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:30:27.974133+00:00
-- url     : https://prove2.me/submissions/c491fc80-ee69-4860-bf1c-e083b2aefcc6

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.NormNum

/-
The measure estimates follow Rémy Degenne's BrownianMotion/Continuity/CoveringNumber.lean
at revision 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (Apache-2.0).
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

private theorem closedBall_center_measure (x : E) (r : ℝ≥0∞) :
    μ (closedEBall x r) = μ (closedEBall (0 : E) r) := by
  have htranslate : closedEBall (0 : E) r = (x + ·) ⁻¹' closedEBall x r := by
    ext y
    simp [edist_eq_enorm_sub]
  rw [htranslate, measure_preimage_add]

private theorem separated_countable_measure (hcnt : C.Countable)
    (hsep : IsSeparated ε C) (hsub : C ⊆ A) :
    C.encard * μ (closedEBall (0 : E) (ε / 2))
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
  let r : ℝ≥0∞ := ε / 2
  have hdis : C.PairwiseDisjoint (fun x => closedEBall x r) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    apply (hsep hx hy hxy).not_ge
    have h₁ : edist x z ≤ r := mem_closedEBall'.mp hz
    have h₂ : edist y z ≤ r := mem_closedEBall'.mp hz'
    exact (edist_triangle_right x y z).trans <| (add_le_add h₁ h₂).trans_eq (ENNReal.add_halves _)
  have hgeom : (⋃ x ∈ C, closedEBall x r) ⊆ A + closedEBall (0 : E) r := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp hz
    have hsubball : z - x ∈ closedEBall (0 : E) r := by
      simpa only [mem_closedEBall, edist_eq_enorm_sub, sub_zero] using hz
    exact ⟨x, hsub hx, z - x, hsubball, by simp⟩
  calc
    C.encard * μ (closedEBall (0 : E) r)
      = ∑' x : C, μ (closedEBall (x : E) r) := by
          simp_rw [closedBall_center_measure μ _ r, ENNReal.tsum_const]
          simp
    _ = μ (⋃ x ∈ C, closedEBall x r) :=
        (measure_biUnion hcnt hdis fun _ _ => isClosed_closedEBall.measurableSet).symm
    _ ≤ μ (A + closedEBall (0 : E) r) := measure_mono hgeom

theorem solution (hC : IsSeparated ε C) (h_subset : C ⊆ A) :
    C.encard * μ (closedEBall (0 : E) (ε / 2))
      ≤ μ (A + closedEBall (0 : E) (ε / 2)) := by
  by_cases hfin : C.Finite
  · exact separated_countable_measure μ hfin.countable hC h_subset
  let f : ℕ → E := Subtype.val ∘ (Set.Infinite.natEmbedding C hfin)
  have hsub : Set.range f ⊆ C := by
    rintro _ ⟨n, rfl⟩
    exact (Set.Infinite.natEmbedding C hfin n).2
  have hinf : (Set.range f).Infinite :=
    Set.infinite_range_of_injective (Subtype.val_injective.comp (Set.Infinite.natEmbedding C hfin).injective)
  have hcard : C.encard = (Set.range f).encard :=
    (Set.Infinite.encard_eq hfin).trans hinf.encard_eq.symm
  rw [hcard]
  exact separated_countable_measure μ (Set.countable_range f) (hC.subset hsub) (hsub.trans h_subset)

