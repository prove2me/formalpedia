-- Prove2me | Theorems.hex_36.hex_d3.Thm_ssc_d1_recursive_schedule
-- name    : ssc_d1_recursive_schedule
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:00.565905+00:00
-- url     : https://prove2.me/theorems/36d3e4cf-85f9-5543-8a3d-5d3e01761bb1
-- title:
--   Every active admissible call takes a genuinely shrinking branch
-- statement:
--   For every sufficiently large size bound the schedule returns no placement exactly at the leaf threshold. Otherwise it returns a valid placement with the prescribed widths, one-eighth shrinkage and enough points in the fixed extension field.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, the quantitative schedule at every depth. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_14.hex_d7.Def_SscSchedule

theorem ssc_d1_recursive_schedule (C : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ (s d : ℕ) {A : Type} (G : Ssc.D1.PortNetwork A), s₀≤s →
      G.Valid (Ssc.D1.degreeLimit s) → G.edges*8^d≤C*s →
      (G.edges≤Ssc.D1.leafThreshold s (Nat.clog 2 s) → Ssc.D1.choosePlacement s d G=none) ∧
      (Ssc.D1.leafThreshold s (Nat.clog 2 s)<G.edges →
        ∃ P : Ssc.D1.CallPlacement G, Ssc.D1.choosePlacement s d G=some P ∧ P.Quantitative s d ∧
          G.edges*(2*2^P.a-1)<2^(Ssc.D1.extensionDegree C s)) := by sorry
