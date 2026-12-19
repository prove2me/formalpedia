-- Prove2me | Theorems.hex_21.hex_f5.Thm_P06_CanonicalANDEncodingWidthComparison
-- name    : P06_CanonicalANDEncodingWidthComparison
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:52:30.208694+00:00
-- url     : https://prove2.me/theorems/21f56d3c-69c2-5f04-aa2f-1793e05d82f3
-- title:
--   Canonical local AND encoding is within a constant factor of any exact encoding
-- statement:
--   Given finite endpoint-indexed source vertices and edge IDs, an arbitrary signed CNF with separately injective vertex-input and edge-output ports, exact two-way AND-output projection, and a finite tree decomposition of its variable–clause incidence graph of width w, the explicit local three-clause AND encoding on separate vertex and edge-output variables has exact AND-output projection and admits a finite incidence-tree decomposition of width at most 20(w+1). This compares the local encoding with every such exact encoding, including those using globally shared auxiliary variables. It does not assert any polynomial-time construction, IPS-certificate bound, or conclusion for inexact projections.
-- source:
--   Combine the public 20(w+1) source-graph decomposition bound with the public local encoding of incidence width at most max(source width,3).

import Definitions.hex_51.hex_3b.Def_P06_PairWidthComparisonModel

theorem P06_CanonicalANDEncodingWidthComparison : PairWidthComparison.Statement := by sorry
