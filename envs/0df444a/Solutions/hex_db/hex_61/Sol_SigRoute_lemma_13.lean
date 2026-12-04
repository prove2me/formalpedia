-- Prove2me | solution 1 for SigRoute.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:11:46.433754+00:00
-- url     : https://prove2.me/submissions/c986d2c8-f193-4079-b6f1-6a9a6caad4a2

import Mathlib
import Definitions.hex_e1.hex_2d.Def_SigRoute_IsProfile
import Definitions.hex_7d.hex_7a.Def_SigRoute_Qgamma
import Definitions.hex_56.hex_02.Def_SigRoute_ArmSound

open MeasureTheory

namespace SigRoute.L13

lemma condProb_bounds {Ω : Type*} {mF m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hF : mF ≤ m0) (E : Set Ω)
    (hE : MeasurableSet E) :
    ∀ᵐ ω ∂μ, condProb μ mF E ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (E.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have h0 : 0 ≤ᵐ[μ] condProb μ mF E :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (by simp) ω)
  have h1 : condProb μ mF E ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    have := condExp_mono (m := mF) hint (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω => Set.indicator_le_self' (by simp) ω)
    rwa [condExp_const hF] at this
  filter_upwards [h0, h1] with ω a b using ⟨a, b⟩

lemma key {Ω : Type*} {mF mG m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hFG : mF ≤ mG) (hG : mG ≤ m0) (R E : Set Ω)
    (hR : MeasurableSet[mG] R) (hE : MeasurableSet E) (c : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ R → condProb μ mG E ω ≤ c) :
    condProb μ mF (R ∩ E) ≤ᵐ[μ] fun ω => c * condProb μ mF R ω := by
  have hEi : Integrable (E.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hRi : Integrable (R.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hG _ hR)
  have hind : (R ∩ E).indicator (fun _ => (1 : ℝ)) = R.indicator (E.indicator fun _ => 1) :=
    (Set.indicator_indicator _ _ _).symm
  have hRE : Integrable ((R ∩ E).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator ((hG _ hR).inter hE)
  -- tower
  have h1 : condProb μ mF (R ∩ E) =ᵐ[μ] μ[μ[(R ∩ E).indicator fun _ => (1 : ℝ)|mG]|mF] :=
    (condExp_condExp_of_le hFG hG).symm
  -- pull out
  have h2 : μ[(R ∩ E).indicator (fun _ => (1 : ℝ))|mG] =ᵐ[μ] R.indicator (condProb μ mG E) := by
    rw [hind]; exact condExp_indicator hEi hR
  have h3 : μ[(R ∩ E).indicator (fun _ => (1 : ℝ))|mG] ≤ᵐ[μ]
      c • R.indicator fun _ => (1 : ℝ) := by
    filter_upwards [h2, h] with ω h2ω hω
    rw [h2ω]
    by_cases hωR : ω ∈ R
    · simp [Set.indicator_of_mem hωR, hω hωR]
    · simp [Set.indicator_of_notMem hωR]
  have h4 := condExp_mono (m := mF) integrable_condExp (hRi.smul c) h3
  have h5 := condExp_smul (m := mF) (μ := μ) c (R.indicator fun _ => (1 : ℝ))
  filter_upwards [h1, h4, h5] with ω a b d
  rw [a]
  refine b.trans ?_
  rw [d]
  rfl

end SigRoute.L13

open SigRoute in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ m) (G : ℕ → MeasurableSpace Ω)
    (ρ : ℕ → Ω → Arm) (a : ℕ → Ω → Bool) (hrun : IsRoutedRun F G ρ a) (N : ℕ)
    (ε : Arm → ℝ) (γ : ℝ) :
    (ArmSound μ G ρ a N ε → ForgeryBound μ F ρ N γ → IsProfile μ F ρ a N (Qgamma ε γ)) ∧
    ∀ q ∈ Qgamma ε γ, q.1 + q.2 ≤ epsEff ε γ := by
  refine ⟨fun hA hγ => ⟨fun q hq => hq.1, fun j hj => ?_⟩, ?_⟩
  · have hG : G j ≤ m := (hrun.G_le_F j).trans (F.le (j + 1))
    have hF : (F j : MeasurableSpace Ω) ≤ m := F.le j
    have hFG := hrun.F_le_G j
    have hRA : MeasurableSet[G j] {ω | ρ j ω = Arm.A} :=
      hrun.route_measurable j (MeasurableSet.singleton Arm.A)
    have hRB : MeasurableSet[G j] {ω | ρ j ω = Arm.B} :=
      hrun.route_measurable j (MeasurableSet.singleton Arm.B)
    have hE : MeasurableSet {ω | a j ω = true} :=
      F.le (j + 1) _ (hrun.answer_measurable j (MeasurableSet.singleton true))
    have hAq := L13.key μ hFG hG _ _ hRA hE (ε Arm.A)
      (by filter_upwards [hA j hj] with ω hω hR; simpa [show ρ j ω = Arm.A from hR] using hω)
    have hBq := L13.key μ hFG hG _ _ hRB hE (ε Arm.B)
      (by filter_upwards [hA j hj] with ω hω hR; simpa [show ρ j ω = Arm.B from hR] using hω)
    -- P[ρ = B | F] = 1 - P[ρ = A | F]
    have hcompl : condProb μ (F j) {ω | ρ j ω = Arm.B} =ᵐ[μ]
        fun ω => 1 - condProb μ (F j) {ω | ρ j ω = Arm.A} ω := by
      have hset : ({ω | ρ j ω = Arm.B}.indicator fun _ => (1 : ℝ)) =
          (fun _ => (1 : ℝ)) - {ω | ρ j ω = Arm.A}.indicator fun _ => (1 : ℝ) := by
        funext ω
        cases h : ρ j ω <;> simp [Set.indicator, h]
      have := condExp_sub (m := F j) (μ := μ) (integrable_const (1 : ℝ))
        ((integrable_const (1 : ℝ)).indicator (hG _ hRA))
      unfold condProb
      rw [hset]
      filter_upwards [this] with ω hω
      rw [hω]
      simp [condExp_const hF]
    filter_upwards [hAq, hBq, hcompl, hγ j hj, L13.condProb_bounds μ hF _ (hG _ hRA),
      L13.condProb_bounds μ hF {ω | ρ j ω = Arm.A ∧ a j ω = true}
        (by rw [Set.ofPred_and]; exact (hG _ hRA).inter hE),
      L13.condProb_bounds μ hF {ω | ρ j ω = Arm.B ∧ a j ω = true}
        (by rw [Set.ofPred_and]; exact (hG _ hRB).inter hE)] with ω h1 h2 h3 h4 h5 h6 h7
    refine ⟨⟨h6, h7⟩, condProb μ (F j) {ω | ρ j ω = Arm.A} ω, ⟨h5.1, h4⟩, ?_, ?_⟩
    · simpa [Set.ofPred_and, mul_comm] using h1
    · rw [← h3]; simpa [Set.ofPred_and, mul_comm] using h2
  · rintro q ⟨-, g, ⟨hg0, hgγ⟩, h1, h2⟩
    unfold epsEff
    have : g * ε Arm.A + (1 - g) * ε Arm.B = ε Arm.B + g * (ε Arm.A - ε Arm.B) := by ring
    have hm : g * (ε Arm.A - ε Arm.B) ≤ γ * max (ε Arm.A - ε Arm.B) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hg0).trans
        (mul_le_mul_of_nonneg_right hgγ (le_max_right _ _))
    linarith
