-- Prove2me | Theorems.hex_33.hex_63.Thm_RefractedLevy2010_Bridges_canonicalPathPushforward
-- name    : RefractedLevy2010.Bridges.canonicalPathPushforward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:06:42.690904+00:00
-- url     : https://prove2.me/theorems/3363a32e-a4ce-5b6d-a0e4-c55c68b056f6
-- title:
--   Exact canonical path pushforward retaining the original path map
-- statement:
--   The Lévy triplet is preserved, the law is a pushforward of the original probability, and every sample path is preserved by the map.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.canonicalPathPushforward {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (S : Type) (mS : MeasurableSpace S) (Q : @Measure S mS)
      (𝓖 : Filtration ℝ≥0 mS) (Y : SpectrallyNegativeLevy Q 𝓖),
      Y.ψ = X.ψ ∧ ∃ J : Ω → S, @Measurable Ω S mΩ mS J ∧
        Q = P.map J ∧ (∀ t ω, Y.X t (J ω) = X.X t ω)  := by sorry
