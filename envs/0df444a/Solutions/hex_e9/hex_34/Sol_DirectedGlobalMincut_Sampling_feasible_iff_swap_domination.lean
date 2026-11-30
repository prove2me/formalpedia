-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.feasible_iff_swap_domination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:13:42.883132+00:00
-- url     : https://prove2.me/submissions/55fc9ee5-48fb-43b3-872b-6874c4abca15

import Mathlib
import Theorems.hex_87.hex_d8.Thm_DirectedGlobalMincut_Sampling_feasible_projection_iff
import Theorems.hex_91.hex_c1.Thm_DirectedGlobalMincut_Sampling_cut_polytope_swap_hull

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace FSD

variable {n m : ℕ}

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) :
    (∃ g, FeasibleFlow (warmNetwork G r T q) g) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m))
      (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, ∑ i, w i * incidence (R i) e ≤ q e := by
  constructor
  · rintro ⟨g, hg⟩
    have h1 := (feasible_projection_iff G r T hT q hq (warmProjection G r T g)).1 ⟨g, hg, rfl⟩
    obtain ⟨h0, hle, htot, hcut⟩ := h1
    obtain ⟨ι, inst, w, R, σ, hw0, hw1, hsw, hdec⟩ :=
      (cut_polytope_swap_hull G r T hT (warmProjection G r T g)).1 ⟨h0, htot, hcut⟩
    exact ⟨ι, inst, w, R, σ, hw0, hw1, hsw, fun e => (hdec e) ▸ hle e⟩
  · rintro ⟨ι, inst, w, R, σ, hw0, hw1, hsw, hle⟩
    let h : Fin m → ℝ := fun e => ∑ i, w i * incidence (R i) e
    obtain ⟨h0, htot, hcut⟩ :=
      (cut_polytope_swap_hull G r T hT h).2 ⟨ι, inst, w, R, σ, hw0, hw1, hsw, fun e => rfl⟩
    obtain ⟨g, hg, _⟩ :=
      (feasible_projection_iff G r T hT q hq h).2 ⟨h0, hle, htot, hcut⟩
    exact ⟨g, hg⟩

end FSD

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e) :
    (∃ g, FeasibleFlow (warmNetwork G r T q) g) ↔
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m))
      (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, ∑ i, w i * incidence (R i) e ≤ q e :=
  FSD.main G r T hT q hq
