-- Prove2me | Theorems.hex_19.hex_97.Thm_ssc_d1_grid_precision
-- name    : ssc_d1_grid_precision
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.010884+00:00
-- url     : https://prove2.me/theorems/1997cf95-1df7-5aab-ab50-4f9045abab24
-- title:
--   Finite-precision recombination with the actual grid multipliers
-- statement:
--   At the manuscript's tapered multiplicities, an error bounded by the stated per-node precision in each quotient coefficient changes the result by at most 2^(-p) in two-adic norm. Both multiplier bounds follow for the actual grid.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, finite-precision recombination. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_44.hex_b0.Def_SscDyadic
import Definitions.hex_c4.hex_60.Def_SscHermite

theorem ssc_d1_grid_precision {a : ℕ} (u M p : ℕ) (uM : u ≤ M) (rep : Ssc.D1.Grid a → ℤ)
    (lift : ∀ z, (rep z : Ssc.D1.Grid a)=z) (exact approx : Ssc.D1.Grid a → ℕ → ℚ) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let D := fun t => 2^(a-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    let weight := Ssc.D1.gridWeight rep u h
    let argument := fun t => -(rep t : ℚ)/(2:ℚ)^(a+1)
    (∀ t ∈ nodes, ∀ j < order t, padicNorm 2 (approx t j - exact t j) ≤
      1/(2:ℚ)^(p+8*h*(D t)+8*M*(a+1))) →
    padicNorm 2 (Ssc.D1.combineJets nodes order weight argument approx -
      Ssc.D1.combineJets nodes order weight argument exact) ≤ 1/(2:ℚ)^p := by sorry
