-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.strictPassageRunningInfimumGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:30:14.134991+00:00
-- url     : https://prove2.me/submissions/75c5ee48-f098-4f69-a159-cc1fab1a09b0

import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Strict lower passage is observed strictly below the level by a later
horizon, and a strict observation by the horizon forces finite passage
no later than the horizon. The finite passage value lies below or at the
boundary; prior values lie at or above it unless passage is immediate. -/
theorem solution (f : ℝ≥0 → ℝ) (a : ℝ) (T : WithTop ℝ≥0)
    (hT : 0 < T) (hf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hBdd : BddBelow (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})) :
    let A := {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ f s < a ∧ t = (s : WithTop ℝ≥0)}
    let τ := sInf A
    let I := sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T})
    (τ < T → I < a) ∧
    (I < a → τ ≠ ⊤ ∧ τ ≤ T) ∧
    (∀ u : ℝ≥0, τ = (u : WithTop ℝ≥0) → f u ≤ a) ∧
    (∀ u : ℝ≥0, (u : WithTop ℝ≥0) < τ → a ≤ f u) := by
  intro A τ I
  have hA (s : ℝ≥0) (hs : 0 < s) (hsa : f s < a) :
      (s : WithTop ℝ≥0) ∈ A := ⟨s, hs, hsa, rfl⟩
  have hfZero {V : WithTop ℝ≥0} (hV : 0 < V) (h0 : f 0 < a) :
      ∃ s : ℝ≥0, 0 < s ∧ (s : WithTop ℝ≥0) < V ∧ f s < a := by
    have hlim : Tendsto f (𝓝[Ioi (0 : ℝ≥0)] 0) (𝓝 (f 0)) :=
      (hf 0).mono (Ioi_subset_Ici_self : Ioi (0 : ℝ≥0) ⊆ Ici 0)
    have hlt : ∀ᶠ s in 𝓝[Ioi (0 : ℝ≥0)] 0, f s < a :=
      hlim (Iio_mem_nhds h0)
    have hbelow : ∀ᶠ s : ℝ≥0 in 𝓝[Ioi (0 : ℝ≥0)] 0, (s : WithTop ℝ≥0) < V :=
      nhdsWithin_le_nhds (WithTop.continuous_coe.continuousAt
        (Iio_mem_nhds (show ((0 : ℝ≥0) : WithTop ℝ≥0) < V by exact hV)))
    have hpos : ∀ᶠ s : ℝ≥0 in 𝓝[Ioi (0 : ℝ≥0)] 0, 0 < s := self_mem_nhdsWithin
    exact (hpos.and (hbelow.and hlt)).exists
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨_, ⟨s, hs, hsa, rfl⟩, hsT⟩ := sInf_lt_iff.mp h
    have hi : I ≤ f s := csInf_le hBdd ⟨s, hsT.le, rfl⟩
    exact hi.trans_lt hsa
  · intro h
    have hne : (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ T}).Nonempty :=
      ⟨f 0, 0, hT.le, rfl⟩
    obtain ⟨_, ⟨s, hsT, rfl⟩, hsa⟩ := exists_lt_of_csInf_lt hne h
    by_cases hs : 0 < s
    · have hj : τ ≤ (s : WithTop ℝ≥0) := sInf_le (hA s hs hsa)
      exact ⟨ne_of_lt (hj.trans_lt (WithTop.coe_lt_top s)), hj.trans hsT⟩
    · have heq : s = 0 := le_antisymm (le_of_not_gt hs) zero_le
      subst s
      obtain ⟨s, hs, hsT, hsa⟩ := hfZero hT hsa
      have hj : τ ≤ (s : WithTop ℝ≥0) := sInf_le (hA s hs hsa)
      exact ⟨ne_of_lt (hj.trans_lt (WithTop.coe_lt_top s)), hj.trans hsT.le⟩
  · intro u hu
    by_contra! h
    have hEv : ∀ᶠ s in 𝓝[Ici u] u, a < f s := (hf u) (Ioi_mem_nhds h)
    obtain ⟨v, hv, hV⟩ := (nhdsGE_basis_Ico u).eventually_iff.mp hEv
    have hsv : τ < (v : WithTop ℝ≥0) := hu ▸ WithTop.coe_lt_coe.mpr hv
    obtain ⟨_, ⟨s, hs, hsa, rfl⟩, hsV⟩ := sInf_lt_iff.mp hsv
    have hus : u ≤ s := WithTop.coe_le_coe.mp (hu ▸ sInf_le (hA s hs hsa))
    exact (not_lt_of_ge hsa.le) (hV ⟨hus, WithTop.coe_lt_coe.mp hsV⟩)
  · intro u hu
    by_contra! h
    by_cases hpos : 0 < u
    · exact (not_le_of_gt hu) (sInf_le (hA u hpos h))
    · have heq : u = 0 := le_antisymm (le_of_not_gt hpos) zero_le
      subst u
      obtain ⟨s, hs, hsτ, hsa⟩ := hfZero (show 0 < τ from hu) h
      exact (not_le_of_gt hsτ) (sInf_le (hA s hs hsa))
