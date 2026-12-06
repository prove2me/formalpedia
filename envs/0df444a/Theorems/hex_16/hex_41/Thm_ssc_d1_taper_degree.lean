-- Prove2me | Theorems.hex_16.hex_41.Thm_ssc_d1_taper_degree
-- name    : ssc_d1_taper_degree
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:50.488056+00:00
-- url     : https://prove2.me/theorems/1641855d-d430-540e-bb84-2a124b495bc6
-- title:
--   Enough tapered jets for the full degree of the deformation
-- statement:
--   With h equal to the ceiling of 3M/u, the positive-multiplicity grid nodes supply strictly more than M(2L−1) coefficients in total. Every single multiplicity is at most 4M.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, tapered orders and degree. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_44.hex_b0.Def_SscDyadic

theorem ssc_d1_taper_degree (a u M : ℕ) (hu : 0 < u) (uM : u ≤ M) :
    let h := (3*M+u-1)/u
    let order := fun t : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0 < order t)
    M*(2*2^a-1) < nodes.sum order ∧ ∀ t, order t ≤ 4*M := by sorry
