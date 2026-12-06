-- Prove2me | Theorems.hex_46.hex_e3.Thm_ssc_d1_finite_calls
-- name    : ssc_d1_finite_calls
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:54.250736+00:00
-- url     : https://prove2.me/theorems/46e3575b-8448-5b48-af1a-0e74df31cfa9
-- title:
--   Invariants for the actual dense-array recursion
-- statement:
--   Every reachable recursive call created by the computed schedule and the computed packet tables preserves the degree promise and positive precision. Edge counts fall eightfold with depth and the number of vertices grows only additively.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, reachable calls. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls

theorem ssc_d1_finite_calls {f : Polynomial ℤ} (mon : f.Monic) (d k s C prec : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)))
    (valid : root.Valid (Ssc.D1.degreeLimit s)) (rootEdges : root.edges≤C*s) (pos : 0<prec)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    G.Valid (Ssc.D1.degreeLimit s) ∧ G.edges*8^depth≤C*s ∧ 0<p ∧ G.left+G.right≤root.left+root.right+3*(C*s)*depth := by sorry
