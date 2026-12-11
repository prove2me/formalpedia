-- Prove2me | solution 1 for SingularityLab.Analysis.norm_le_sym
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:20:37.001972+00:00
-- url     : https://prove2.me/submissions/63499c80-a13d-4915-8d6a-0cb418eeaf33

import Mathlib
import Theorems.hex_44.hex_59.Thm_SingularityLab_Analysis_norm_le_fwd


section




namespace SingularityLab.Analysis

open Set Metric Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]





/-- **Two-sided Grönwall bound** on `[t₀−T, t₀+T]` (time reflection for the backward half). -/
private theorem __p2m_sourceProof_0bbe7369fbf5b21f {r r' : ℝ → G} {t₀ T δ K η : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hη : 0 ≤ η)
    (hd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt r (r' t) (Icc (t₀ - T) (t₀ + T)) t)
    (hb : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r' t‖ ≤ K * ‖r t‖ + η) (h0 : ‖r t₀‖ ≤ δ) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖r t‖ ≤ (δ + η * T) * Real.exp (K * T) := by
  have hsub : Icc t₀ (t₀ + T) ⊆ Icc (t₀ - T) (t₀ + T) := Icc_subset_Icc_left (by linarith)
  intro t ht
  rcases le_total t₀ t with h | h
  · exact norm_le_fwd hT hδ hK hη (fun s hs => (hd s (hsub hs)).mono hsub)
      (fun s hs => hb s (hsub hs)) h0 t ⟨h, ht.2⟩
  · -- backward half: `g u = r (t₀ - u)` on `[0, T]`
    set g : ℝ → G := fun u => r (t₀ - u)
    have hmaps : MapsTo (fun u : ℝ => t₀ - u) (Icc 0 (0 + T)) (Icc (t₀ - T) (t₀ + T)) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hgd : ∀ u ∈ Icc 0 (0 + T), HasDerivWithinAt g (-r' (t₀ - u)) (Icc 0 (0 + T)) u := by
      intro u hu
      have hl : HasDerivWithinAt (fun u : ℝ => t₀ - u) (-1) (Icc 0 (0 + T)) u :=
        ((hasDerivAt_id u).const_sub t₀).hasDerivWithinAt
      have := (hd (t₀ - u) (hmaps hu)).scomp u hl hmaps
      simpa [g, Function.comp_def] using this
    have hgb : ∀ u ∈ Icc 0 (0 + T), ‖-r' (t₀ - u)‖ ≤ K * ‖g u‖ + η := by
      intro u hu
      rw [norm_neg]; exact hb _ (hmaps hu)
    have := norm_le_fwd hT hδ hK hη hgd hgb (by simpa [g] using h0) (t₀ - t)
      ⟨by linarith, by linarith [ht.1]⟩
    simpa [g] using this

end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_0bbe7369fbf5b21f) := @SingularityLab.Analysis.__p2m_sourceProof_0bbe7369fbf5b21f
