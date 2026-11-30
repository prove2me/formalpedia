-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.jointLaw_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:55.698628+00:00
-- url     : https://prove2.me/submissions/907deac3-e88e-410f-b686-a3b25b56c9cb

import Mathlib
import Definitions.hex_d4.hex_66.Def_FoundationsRL_PosteriorSampling_jointLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSA_restrict

lemma restrict_succ {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (π : BanditPolicy A) (m : ℕ) :
    (jointLaw μ π (m + 1)).map (fun p => (p.1, fun s : Fin m => p.2 s.castSucc)) =
      jointLaw μ π m := by
  rw [jointLaw, extendLaw, Measure.map_map]
  · have : ((fun p : BanditModel A × BanditHistory A (m + 1) =>
        (p.1, fun s : Fin m => p.2 s.castSucc)) ∘
        fun x : (BanditModel A × BanditHistory A m) × (Fin A × ℝ) =>
          (x.1.1, appendRound x.1.2 x.2)) = Prod.fst := by
      funext x
      simp [appendRound, Fin.snoc_castSucc]
    rw [this]
    exact Measure.fst_compProd _ _
  · exact measurable_fst.prodMk (measurable_pi_lambda _ fun s =>
      (measurable_pi_apply _).comp measurable_snd)
  · exact (measurable_fst.comp measurable_fst).prodMk
      (measurable_appendRound.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

end PSA_restrict

theorem solution {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (π : BanditPolicy A) {n m : ℕ} (hnm : n ≤ m) :
    (jointLaw μ π m).map (fun p => (p.1, fun s : Fin n => p.2 (Fin.castLE hnm s))) = jointLaw μ π n := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    have : (fun p : BanditModel A × BanditHistory A 0 =>
        (p.1, fun s : Fin 0 => p.2 (Fin.castLE hnm s))) = id := by
      funext p; simp
    rw [this, Measure.map_id]
  | succ m ih =>
    rcases Nat.lt_or_ge m n with h | h
    · obtain rfl : n = m + 1 := by omega
      have : (fun p : BanditModel A × BanditHistory A (m + 1) =>
          (p.1, fun s : Fin (m + 1) => p.2 (Fin.castLE hnm s))) = id := by
        funext p; simp
      rw [this, Measure.map_id]
    · have hc : (fun p : BanditModel A × BanditHistory A (m + 1) =>
          (p.1, fun s : Fin n => p.2 (Fin.castLE hnm s))) =
          (fun p : BanditModel A × BanditHistory A m =>
            (p.1, fun s : Fin n => p.2 (Fin.castLE h s))) ∘
          (fun p : BanditModel A × BanditHistory A (m + 1) =>
            (p.1, fun s : Fin m => p.2 s.castSucc)) := by
        funext p; simp
      rw [hc, ← Measure.map_map, PSA_restrict.restrict_succ, ih h]
      · exact measurable_fst.prodMk (measurable_pi_lambda _ fun s =>
          (measurable_pi_apply _).comp measurable_snd)
      · exact measurable_fst.prodMk (measurable_pi_lambda _ fun s =>
          (measurable_pi_apply _).comp measurable_snd)
