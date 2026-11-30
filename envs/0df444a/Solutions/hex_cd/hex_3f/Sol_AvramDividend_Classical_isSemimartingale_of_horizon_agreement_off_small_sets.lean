-- Prove2me | solution 1 for AvramDividend.Classical.isSemimartingale_of_horizon_agreement_off_small_sets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:20:49.188208+00:00
-- url     : https://prove2.me/submissions/1fb28d04-e248-488e-9b12-0ffa52792d01

import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_06.hex_c4.Def_SourceProof_42afccfd7ebdae0f6473035d
import Definitions.hex_d6.hex_dc.Def_SourceProof_faea1308e58b2b1b6deb90cf
import Definitions.hex_e5.hex_e9.Def_SourceProof_056f0ffa0965e1b3a522e2ff
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → ℝ)
    (ha : Adapted F X) (hc : HasCadlagPaths X P)
    (happrox : ∀ T : ℝ≥0, ∃ (Y : ℕ → ℝ≥0 → Ω → ℝ) (E : ℕ → Set Ω),
      (∀ n, IsSemimartingale (Y n) F P) ∧
      (∀ n ω, ω ∉ E n → ∀ t : ℝ≥0, t ≤ T → X t ω = Y n t ω) ∧
      Tendsto (fun n => P (E n)) atTop (𝓝 0)) :
    IsSemimartingale X F P := by
  intro T
  change IsTotalSemimartingale
    (stoppedProcess X (ProbabilityTheory.FiniteStoppingTime.const F T).withTop) F P
  rw [Prove2MeSourceProof.h_faea1308e58b2b1b6deb90cf]
  obtain ⟨Y, E, hY, heq, hsmall⟩ := happrox T
  refine ⟨fun t => (ha _).mono (F.mono (min_le_left t T)) le_rfl,
    hc.mono (fun _ h => Prove2MeSourceProof.h_056f0ffa0965e1b3a522e2ff h T), ?_⟩
  apply Prove2MeSourceProof.h_42afccfd7ebdae0f6473035d
    (fun n t => Y n (min t T)) E ?_ ?_ hsmall
  · intro n
    have h := (hY n T).2.2
    change IsGoodIntegrator
      (stoppedProcess (Y n) (ProbabilityTheory.FiniteStoppingTime.const F T).withTop) F P at h
    rwa [Prove2MeSourceProof.h_faea1308e58b2b1b6deb90cf] at h
  · intro n ω hn t
    exact heq n ω hn (min t T) (min_le_right t T)
