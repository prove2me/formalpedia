-- Prove2me | Theorems.hex_03.hex_0a.Thm_ssc_d1_reachable_precision_budget
-- name    : ssc_d1_reachable_precision_budget
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:52.272423+00:00
-- url     : https://prove2.me/theorems/030a8969-a661-55f2-a155-a0a556092125
-- title:
--   Amortized precision on every reachable call
-- statement:
--   Along every actual recursive call, depth plus remaining edges never exceeds the root edge count, and the current precision plus 64 times its edge count times the original scale is bounded by the corresponding root quantity.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recursion depth and precision. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls

theorem ssc_d1_reachable_precision_budget {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    depth+G.edges≤root.edges ∧ p+64*G.edges*s≤prec+64*root.edges*s := by sorry
