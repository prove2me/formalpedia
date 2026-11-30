-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.full_sequence_stationarity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:42:26.963876+00:00
-- url     : https://prove2.me/submissions/ffc59079-3d7b-4089-a4bc-5f07a7a58375

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon
import Theorems.hex_07.hex_39.Thm_MuonLastIterate110_Stochastic_theorem_c_1
import Theorems.hex_48.hex_e4.Thm_MuonLastIterate110_Stochastic_lemma_c_5
import Theorems.hex_31.hex_44.Thm_MuonLastIterate110_Stochastic_pathwise_energy
import Theorems.hex_6c.hex_99.Thm_MuonLastIterate110_Stochastic_ae_summable_of_lintegral

open Filter Topology MeasureTheory
open scoped ENNReal

namespace MuonLastIterate110.Stochastic.MainGlue

open MuonLastIterate110.Stochastic

theorem state_congr {m n : ℕ} (S : Muon m n) (ζ ζ' : ℕ → Mat m n)
    (h : ∀ t, ζ (t + 1) = ζ' (t + 1)) : ∀ k, S.state ζ k = S.state ζ' k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Muon.state, Muon.step, ih, h]

theorem W_congr {m n : ℕ} (S : Muon m n) (ζ ζ' : ℕ → Mat m n)
    (h : ∀ t, ζ (t + 1) = ζ' (t + 1)) (t : ℕ) : S.W ζ t = S.W ζ' t := by
  simp only [Muon.W, state_congr S ζ ζ' h]

theorem g_congr {m n : ℕ} (S : Muon m n) (ζ ζ' : ℕ → Mat m n)
    (h : ∀ t, ζ (t + 1) = ζ' (t + 1)) (t : ℕ) : S.g ζ t = S.g ζ' t := by
  simp only [Muon.g, W_congr S ζ ζ' h]

theorem r_congr {m n : ℕ} (S : Muon m n) (ζ ζ' : ℕ → Mat m n)
    (h : ∀ t, ζ (t + 1) = ζ' (t + 1)) (t : ℕ) : S.r ζ (t + 1) = S.r ζ' (t + 1) := by
  simp only [Muon.r, Muon.N, Muon.G, Muon.M, g_congr S ζ ζ' h, state_congr S ζ ζ' h, h]

theorem admissible_of_sched {m n : ℕ} (S : Muon m n) (hJ : 1 ≤ S.J) (hε : 0 ≤ S.ε)
    (η₀ p α₀ q : ℝ) (hη₀ : 0 < η₀) (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ 1) (hq0 : 0 < q)
    (hsched : S.PolySchedule η₀ p α₀ q) (hθ : S.ThetaChoice) : S.Admissible := by
  refine ⟨hJ, hε, fun t ht => ?_⟩
  obtain ⟨hη, hβ⟩ := hsched t ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpos : (0 : ℝ) < (t : ℝ) ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
  have hle : (t : ℝ) ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht' (by linarith)
  have hβ0 : 0 ≤ S.β t := by rw [hβ]; nlinarith
  have hβ1 : S.β t < 1 := by rw [hβ]; nlinarith
  refine ⟨?_, hβ0, hβ1, ?_⟩
  · rw [hη]; exact mul_pos hη₀ (Real.rpow_pos_of_pos (by linarith) _)
  · rcases hθ with h | h
    · rw [h t ht]; norm_num
    · rw [h t ht]; exact ⟨hβ0, hβ1.le⟩

theorem eta_shift {m n : ℕ} (S : Muon m n) (η₀ p α₀ q : ℝ)
    (hsched : S.PolySchedule η₀ p α₀ q) (t : ℕ) :
    S.η (t + 1) = η₀ * ((t + 1 : ℕ) : ℝ) ^ (-p) :=
  (hsched (t + 1) (by omega)).1

theorem sq_summable {m n : ℕ} (S : Muon m n) (η₀ p α₀ q : ℝ) (hp : 1 / 2 < p)
    (hsched : S.PolySchedule η₀ p α₀ q) : Summable (fun t : ℕ => S.η (t + 1) ^ 2) := by
  have h1 : Summable (fun t : ℕ => ((t : ℝ)) ^ (-2 * p)) :=
    Real.summable_nat_rpow.2 (by linarith)
  have h2 := (summable_nat_add_iff 1).2 h1
  refine (h2.mul_left (η₀ ^ 2)).congr (fun t => ?_)
  rw [eta_shift S η₀ p α₀ q hsched t, mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast; ring_nf

theorem div_sum {m n : ℕ} (S : Muon m n) (η₀ p α₀ q : ℝ) (hη₀ : 0 < η₀) (hp : p ≤ 1)
    (hsched : S.PolySchedule η₀ p α₀ q) :
    Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc 1 T, S.η t) atTop atTop := by
  have h1 : ¬ Summable (fun t : ℕ => ((t : ℝ)) ^ (-p)) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 : ¬ Summable (fun t : ℕ => S.η (t + 1)) := by
    intro hs
    apply h1
    have h3 : Summable (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ (-p)) := by
      refine (hs.mul_left η₀⁻¹).congr (fun t => ?_)
      rw [eta_shift S η₀ p α₀ q hsched t]; field_simp
    exact (summable_nat_add_iff 1).1 h3
  have hnn : ∀ t : ℕ, 0 ≤ S.η (t + 1) := fun t => by
    rw [eta_shift S η₀ p α₀ q hsched t]; positivity
  have h4 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 h2
  refine h4.congr (fun T => ?_)
  have : Finset.Icc 1 T = Finset.Ico 1 (T + 1) := rfl
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp only [show T + 1 - 1 = T from by omega, add_comm 1]

end MuonLastIterate110.Stochastic.MainGlue

open MuonLastIterate110.Stochastic MuonLastIterate110.Stochastic.MainGlue

theorem solution {m n : ℕ} (S : Muon m n) (L Finf : ℝ)
    (hF : Assumption31 S.F L Finf) (hJ : 1 ≤ S.J) (hε : 0 ≤ S.ε)
    (η₀ p α₀ q : ℝ) (hη₀ : 0 < η₀) (hα₀ : 0 < α₀) (hα₀' : α₀ ≤ 1)
    (hp : 3 / 4 < p) (hp' : p ≤ 1) (hq : 2 * (1 - p) < q) (hq' : q < 2 * p - 1)
    (hsched : S.PolySchedule η₀ p α₀ q) (hθ : S.ThetaChoice)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (ζ : ℕ → Ω → Mat m n) (σ : ℝ) (hnoise : NoiseModel S μ ℱ ζ σ) :
    (∀ᵐ ω ∂μ, Tendsto (fun t => ‖S.g (fun s => ζ s ω) t‖) atTop (𝓝 0)) ∧
    Tendsto (fun t => ∫⁻ ω, ENNReal.ofReal (‖S.g (fun s => ζ s ω) t‖ ^ 2) ∂μ) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂μ, Summable (fun t : ℕ => S.η (t + 1) * psi S.ε ‖S.g (fun s => ζ s ω) (t + 1)‖)) ∧
    (∀ᵐ ω ∂μ, Summable (fun t : ℕ => S.η (t + 1) * ‖S.g (fun s => ζ s ω) (t + 1)‖ ^ 2)) := by
  have hq0 : 0 < q := by linarith
  have hS := admissible_of_sched S hJ hε η₀ p α₀ q hη₀ hα₀ hα₀' hq0 hsched hθ
  have hdiv := div_sum S η₀ p α₀ q hη₀ hp' hsched
  have hsq := sq_summable S η₀ p α₀ q (by linarith) hsched
  -- measurable modification of the noise
  have hae : ∀ t, AEStronglyMeasurable (ζ (t + 1)) μ := fun t => (hnoise t).2.2.1.1
  let ζ' : ℕ → Ω → Mat m n := fun t => match t with
    | 0 => fun _ => 0
    | k + 1 => (hae k).mk _
  have hζ'm : ∀ t, Measurable (ζ' t) := by
    intro t
    cases t with
    | zero => exact measurable_const
    | succ k => exact (hae k).stronglyMeasurable_mk.measurable
  have hall : ∀ᵐ ω ∂μ, ∀ t, ζ (t + 1) ω = ζ' (t + 1) ω :=
    ae_all_iff.2 (fun t => (hae t).ae_eq_mk)
  have hEq : ∀ᵐ ω ∂μ, (∀ t, S.g (fun s => ζ s ω) t = S.g (fun s => ζ' s ω) t) ∧
      (∀ t, S.r (fun s => ζ s ω) (t + 1) = S.r (fun s => ζ' s ω) (t + 1)) := by
    filter_upwards [hall] with ω hω
    exact ⟨g_congr S _ _ hω, r_congr S _ _ hω⟩
  -- (C.22) for the original noise, transferred
  have hC5 := (lemma_c_5 S L Finf hF hJ hε η₀ p α₀ q hη₀ hα₀ hα₀' hq0 (by linarith) (by linarith)
    hsched hθ μ ℱ ζ σ hnoise).2.2 hp hp' hq hq'
  have hC5' : (∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
      ∫⁻ ω, ‖S.r (fun s => ζ' s ω) (t + 1)‖ₑ ∂μ) ≠ ∞ := by
    convert hC5 using 4 with t
    refine lintegral_congr_ae ?_
    filter_upwards [hEq] with ω hω
    rw [hω.2 t]
  obtain ⟨hC1a, hC1b⟩ := (theorem_c_1 S L Finf hF hS hdiv hsq).2 μ ζ' hζ'm hC5'
  obtain ⟨-, -, -, -, hQ⟩ := ae_summable_of_lintegral S L Finf hF hS μ ζ' hζ'm
  have hsumr := (hQ hC5').2
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hC1a, hEq] with ω h1 h2
    simpa only [h2.1] using h1
  · refine hC1b.congr (fun t => ?_)
    refine lintegral_congr_ae ?_
    filter_upwards [hEq] with ω hω
    rw [hω.1 t]
  · filter_upwards [hsumr, hEq] with ω h1 h2
    have := (pathwise_energy S L Finf hF hS hsq _ h1).2.2.1
    simpa only [h2.1] using this
  · filter_upwards [hsumr, hEq] with ω h1 h2
    have := (pathwise_energy S L Finf hF hS hsq _ h1).2.2.2
    simpa only [h2.1] using this
