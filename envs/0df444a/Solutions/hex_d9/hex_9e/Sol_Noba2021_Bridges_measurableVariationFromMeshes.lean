-- Prove2me | solution 1 for Noba2021.Bridges.measurableVariationFromMeshes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:34:21.845964+00:00
-- url     : https://prove2.me/submissions/ea515d86-d46b-4e8d-8701-28aca931437c

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (Q : ℕ → ℝ≥0 → ℝ≥0) (u : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hQ : ∀ k, Monotone (Q k))
    (hmap : ∀ k, MapsTo (Q k) (Icc 0 T) (Icc 0 T))
    (hu : ∀ k, Monotone (u k))
    (himage : ∀ k, Q k '' Icc 0 T = u k '' Iic (N k))
    (hlim : ∀ ω s, s ∈ Icc 0 T → Tendsto (fun k => X (Q k s) ω) atTop (𝓝 (X s ω)))
    (hm : ∀ s ≤ T, Measurable (X s)) :
    Measurable (fun ω => eVariationOn (fun s => X s ω) (Icc 0 T)) := by
  let G (k : ℕ) (ω : Ω) :=
    ∑ i ∈ Finset.range (N k), edist (X (u k i) ω) (X (u k (i+1)) ω)
  have he (ω : Ω) (k : ℕ) :
      eVariationOn (fun s => X (Q k s) ω) (Icc 0 T) = G k ω := by
    change eVariationOn ((fun s => X s ω) ∘ Q k) (Icc 0 T) = _
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ ((hQ k).monotoneOn (Icc 0 T)),himage,
      eVariationOn.image_range_of_monotone _ (hu k)]
  have he' (ω : Ω) : eVariationOn (fun s => X s ω) (Icc 0 T) = ⨆ k, G k ω := by
    apply le_antisymm
    · by_contra! h
      have hh := eVariationOn.lowerSemicontinuous_aux (F := fun k s => X (Q k s) ω)
        (p := atTop) (fun s hs => hlim ω s hs) h
      obtain ⟨k,hk⟩ := hh.exists
      exact hk.not_ge (he ω k ▸ le_iSup (fun k => G k ω) k)
    · apply iSup_le
      intro k
      rw [← he ω k]
      exact eVariationOn.comp_le_of_monotoneOn _ _ ((hQ k).monotoneOn (Icc 0 T)) (hmap k)
  simp_rw [he']
  refine Measurable.iSup fun k => ?_
  have hU (i : ℕ) (hi : i ≤ N k) : u k i ≤ T := by
    have hh : u k i ∈ Q k '' Icc 0 T := by
      rw [himage]
      exact ⟨i,hi,rfl⟩
    obtain ⟨s,hs,eq⟩ := hh
    exact eq ▸ (hmap k hs).2
  exact Finset.measurable_sum _ fun i hi =>
    (hm _ (hU i (Finset.mem_range.mp hi).le)).edist
      (hm _ (hU (i+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))))
