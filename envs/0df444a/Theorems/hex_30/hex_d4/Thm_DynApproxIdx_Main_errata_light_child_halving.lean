-- Prove2me | Theorems.hex_30.hex_d4.Thm_DynApproxIdx_Main_errata_light_child_halving
-- name    : DynApproxIdx.Main.errata_light_child_halving
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:56:48.05416+00:00
-- url     : https://prove2.me/theorems/30d41a5b-a01d-5d63-84bc-c70ff4c70b74
-- title:
--   A constructive reference path whose off-path buckets have at most half the keys
-- statement:
--   The path follows a strict-majority child and stops when no such child exists. Following any prefix retains exactly the multiset of suffixes belonging to keys with that prefix. If the query continues past its first divergence from the reference, the child containing that next query symbol holds at most half as many keys as the original dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, centroid paths for errata searches.

import Definitions.hex_7c.hex_aa.Def_DynApproxIdx_Main_MajorityReference

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.MajorityReference

theorem errata_light_child_halving (keys : List Word) :
    (∀ p s, (follow keys p).count s = keys.count (p++s)) ∧
    ∀ p : Word, lcp (heavy keys) p < p.length →
      2*(offChild keys p).length ≤ keys.length := by sorry
end DynApproxIdx.Main
