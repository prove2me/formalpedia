-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_value_function_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:47:09.540492+00:00
-- url     : https://prove2.me/submissions/44ed044d-6be1-40ad-bd93-b6ca2db076cd

import Theorems.hex_09.hex_74.Thm_DynPrincipalAgent_HJB_lemma_4_7_value_lower_bound

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (hIh0 : Measurable fun s : ℝ => M.Ih θ s 0)
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ) (hgm : Measurable g)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0))
    (hbdd : BddAbove (M.valSetWith S g θ t x)) :
    g t - M.uWith S g θ t x ≤ ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
      (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
        ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ +
          Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ)) := by
  obtain ⟨v, hv, hle⟩ := DynPrincipalAgent.HJB.lemma_4_7_value_lower_bound M θ hM h31 S t δ hδ hδ1 htδ hδs I hI hIc hIh0 x hx1 hx hx2 g ρ₀ K hgm hgK hgρ hρ
  have hsup : v ≤ M.uWith S g θ t x := by
    unfold Model.uWith
    rw [Real.toNNReal_coe]
    exact le_csSup hbdd hv
  linarith

