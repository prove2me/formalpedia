-- Prove2me | Theorems.hex_08.hex_9e.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_output_matching_of_sample_limit
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_output_matching_of_sample_limit
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:14:44.498259+00:00
-- url     : https://prove2.me/theorems/089eacbf-f74f-5e5a-ad46-73a91800b101
-- title:
--   RAM output matching under a uniform sample limit
-- statement:
--   For unit reference and replay tapes, a successful reference run and a uniform bound on sampled block sizes imply a matching RAM execution with the prescribed resource bounds.

import Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling
import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open MeasureTheory VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_output_matching_of_sample_limit (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ z ∈ G, z.weight = 1) (dense : n < G.length)
    (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) (ω : ℕ → ℝ) :
    let Δ := initialMaxDegree n G
    let q := 1-budgetSamplingRate K m η Δ
    let F := replayTape K n m T η q G S
    let S' := replayAdversary K n m T η q G S
    0 < q → q < 1 → (∀ i, ω i ∈ Set.Ico (0:ℝ) 1) → (∀ i, F ω i ∈ Set.Ico (0:ℝ) 1) →
    (∀ start ≤ 8*(G.length+1)^2, ∀ len ≤ ⌊Δ⌋₊,
      (gapSelect q (F ω) start 0 len).length <
        ⌈2*(1-q)*(⌊Δ⌋₊:ℕ)⌉₊ + (⌈c⌉₊+8)*((max 2 m).log2+1)) →
    ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
    SampledExecutionMatches K n m T η G S S' (sampledTransferBounds K c) (F ω) ω := by sorry
