-- Prove2me | solution 1 for MetricTSPSublinear.lemma_9_1_ramF
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:00:44.262072+00:00
-- url     : https://prove2.me/submissions/a91a7303-721e-4582-b0ae-86e619929af0

import Definitions.hex_93.hex_dc.Def_MTSPR_TAU9A

open scoped Classical

open MetricTSPSublinear in
theorem solution :
    ∀ ε a : ℚ, 0 < ε → ε ≤ 1 / 10 ^ 7 → 0 < a → (a : ℝ) ≤ MTSPS9E.amax (ε : ℝ) →
      MTSPS9F.RamInterface (ε : ℝ) (a : ℝ) :=
  MTSPS12.lemma_9_1_ramF_full
