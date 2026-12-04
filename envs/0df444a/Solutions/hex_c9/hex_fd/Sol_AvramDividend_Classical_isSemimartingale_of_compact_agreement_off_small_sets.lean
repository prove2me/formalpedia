-- Prove2me | solution 1 for AvramDividend.Classical.isSemimartingale_of_compact_agreement_off_small_sets
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:53.825494+00:00
-- url     : https://prove2.me/submissions/abf281af-2a17-4617-956b-2523b39a72d7

import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_10.hex_d2.Def_SourceProof_1557efb7e848f4cf57c0170c
import Definitions.hex_06.hex_c4.Def_SourceProof_42afccfd7ebdae0f6473035d
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : ℝ≥0 → Ω → ℝ)
    (ha : Adapted 𝓕 X) (hc : HasCadlagPaths X P)
    (hApprox : ∀ T : ℝ≥0, ∃ (Y : ℕ → ℝ≥0 → Ω → ℝ) (E : ℕ → Set Ω),
      (∀ n, IsSemimartingale (Y n) 𝓕 P) ∧
      (∀ n ω, ω ∉ E n → ∀ t ≤ T, X t ω = Y n t ω) ∧
      Tendsto (fun n => P (E n)) atTop (𝓝 0)) :
    IsSemimartingale X 𝓕 P := by
  intro T
  obtain ⟨Y, E, hY, heq, hsmall⟩ := hApprox T
  let τ : Ω → WithTop ℝ≥0 := fun _ => (T : WithTop ℝ≥0)
  have stop (Z : ℝ≥0 → Ω → ℝ) :
      stoppedProcess Z τ = fun t ω => Z (min t T) ω := by
    funext t ω
    simp only [stoppedProcess, τ, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  change IsTotalSemimartingale (stoppedProcess X τ) 𝓕 P
  refine ⟨?_, Prove2MeSourceProof.h_1557efb7e848f4cf57c0170c hc τ, ?_⟩
  · rw [stop X]
    intro t
    exact ha.measurable_le (min_le_left t T)
  · refine Prove2MeSourceProof.h_42afccfd7ebdae0f6473035d (fun n => stoppedProcess (Y n) τ) E (fun n => (hY n T).2.2) ?_ hsmall
    intro n ω hω t
    rw [stop X, stop (Y n)]
    exact heq n ω hω (min t T) (min_le_right t T)
