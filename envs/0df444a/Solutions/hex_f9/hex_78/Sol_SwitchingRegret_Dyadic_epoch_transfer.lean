-- Prove2me | solution 1 for SwitchingRegret.Dyadic.epoch_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:07:31.813807+00:00
-- url     : https://prove2.me/submissions/14f26c13-a7d5-4f25-9b84-5844ee2a159f

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation
import Theorems.hex_39.hex_37.Thm_SwitchingRegret_Dyadic_run_epoch_agree
import Theorems.hex_80.hex_be.Thm_SwitchingRegret_Dyadic_run_measurable
import Theorems.hex_93.hex_b6.Thm_SwitchingRegret_Dyadic_pi_update_preserving

open MeasureTheory

noncomputable section

namespace SwitchingRegret.Dyadic.RunTransfer
open SwitchingRegret.Dyadic

instance Run_uniform01_prob : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01, Measure.restrict_apply, Real.volume_Ioo]⟩

instance Run_epochLaw_prob (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

instance Run_runLaw_prob (T : ℕ) : IsProbabilityMeasure (runLaw T) := by
  unfold runLaw; infer_instance

theorem Run_epochStart_pos {K T : ℕ} (R : Trajectory K T) (j : ℕ) : 1 ≤ epochStart R j := by
  unfold epochStart
  split_ifs with hne
  · have := Finset.min'_mem _ hne
    unfold epochRounds at this
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    exact this.1.1
  · omega

theorem transfer_main {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (j : ℕ) (hj : j ∈ Finset.Icc 1 T)
    (G : ℕ → EpochSeed T → ℝ) (hGm : ∀ tau ∈ Finset.Icc 1 T, Measurable (G tau))
    (hGb : ∃ M : ℝ, ∀ tau ∈ Finset.Icc 1 T, ∀ xi, |G tau xi| ≤ M) :
    let F := fun omega : RunSeed T => if epochStart (run ell omega) j ≤ T then
      G (epochStart (run ell omega) j) (omega (timeKey T j)) else 0
    Integrable F (runLaw T) ∧
      ∫ omega, F omega ∂runLaw T = ∫ omega, (if epochStart (run ell omega) j ≤ T then
        ∫ xi, G (epochStart (run ell omega) j) xi ∂epochLaw T else 0) ∂runLaw T := by
  intro F
  obtain ⟨M, hM⟩ := hGb
  set key := timeKey T j with hkey
  have hτ : Measurable fun omega : RunSeed T => epochStart (run ell omega) j :=
    (run_measurable (T := T) ell (fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩)).2.2.2.2.1 j
  -- F as a finite sum
  have hFsum : F = fun omega => ∑ tau ∈ Finset.Icc 1 T,
      (if epochStart (run ell omega) j = tau then G tau (omega key) else 0) := by
    funext omega
    simp only [F]
    rw [Finset.sum_ite_eq, hkey]
    by_cases h : epochStart (run ell omega) j ≤ T
    · rw [if_pos h, if_pos (Finset.mem_Icc.mpr ⟨Run_epochStart_pos _ _, h⟩)]
    · rw [if_neg h, if_neg (fun hm => h (Finset.mem_Icc.mp hm).2)]
  have hFm : Measurable F := by
    rw [hFsum]
    refine Finset.measurable_sum _ (fun tau htau => ?_)
    refine Measurable.ite ?_ ((hGm tau htau).comp (measurable_pi_apply key)) measurable_const
    exact hτ (measurableSet_singleton tau)
  have hFb : ∀ omega, ‖F omega‖ ≤ |M| := by
    intro omega
    simp only [F, Real.norm_eq_abs]
    split_ifs with h
    · exact le_trans (hM _ (Finset.mem_Icc.mpr ⟨Run_epochStart_pos _ _, h⟩) _) (le_abs_self M)
    · simp
  have hFi : Integrable F (runLaw T) :=
    Integrable.of_bound hFm.aestronglyMeasurable |M| (Filter.Eventually.of_forall hFb)
  refine ⟨hFi, ?_⟩
  have hmp := pi_update_preserving (fun _ : Fin (T + 1) => epochLaw T) (epochLaw T) key Prod.snd
    (measurePreserving_snd (μ := epochLaw T) (ν := epochLaw T))
  have hmpm : runLaw T = Measure.pi (fun _ : Fin (T + 1) => epochLaw T) := rfl
  rw [← hmpm] at hmp
  set Ψ := fun p : RunSeed T × EpochSeed T => Function.update p.1 key (Prod.snd (p.1 key, p.2))
    with hΨ
  have hcompi : Integrable (F ∘ Ψ) ((runLaw T).prod (epochLaw T)) :=
    (hmp.integrable_comp hFm.aestronglyMeasurable).mpr hFi
  calc ∫ omega, F omega ∂runLaw T
      = ∫ omega, F omega ∂(Measure.map Ψ ((runLaw T).prod (epochLaw T))) := by
        rw [hmp.map_eq]
    _ = ∫ p, F (Ψ p) ∂((runLaw T).prod (epochLaw T)) :=
        integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hFm.aestronglyMeasurable)
    _ = ∫ omega, ∫ xi, F (Ψ (omega, xi)) ∂epochLaw T ∂runLaw T := integral_prod _ hcompi
    _ = _ := by
        congr 1
        funext omega
        have hpt : ∀ xi, F (Ψ (omega, xi)) = if epochStart (run ell omega) j ≤ T then
            G (epochStart (run ell omega) j) xi else 0 := by
          intro xi
          simp only [F, hΨ]
          rw [(run_epoch_agree hK hT ell hell omega j hj).1 xi, Function.update_self]
        simp_rw [hpt]
        split_ifs
        · rfl
        · simp

end SwitchingRegret.Dyadic.RunTransfer

end

open SwitchingRegret.Dyadic

theorem solution {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (j : ℕ) (hj : j ∈ Finset.Icc 1 T)
    (G : ℕ → EpochSeed T → ℝ) (hGm : ∀ tau ∈ Finset.Icc 1 T, Measurable (G tau))
    (hGb : ∃ M : ℝ, ∀ tau ∈ Finset.Icc 1 T, ∀ xi, |G tau xi| ≤ M) :
    let F := fun omega : RunSeed T => if epochStart (run ell omega) j ≤ T then
      G (epochStart (run ell omega) j) (omega (timeKey T j)) else 0
    Integrable F (runLaw T) ∧
      ∫ omega, F omega ∂runLaw T = ∫ omega, (if epochStart (run ell omega) j ≤ T then
        ∫ xi, G (epochStart (run ell omega) j) xi ∂epochLaw T else 0) ∂runLaw T :=
  SwitchingRegret.Dyadic.RunTransfer.transfer_main hK hT ell hell j hj G hGm hGb
