-- Prove2me | Theorems.hex_38.hex_98.Thm_HsVirial_hardSphereTreeParentEdge_mem
-- name    : HsVirial.hardSphereTreeParentEdge_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:26.587677+00:00
-- url     : https://prove2.me/theorems/3898b7f0-144d-5a41-b565-3199c420aa5e
-- title:
--   Hs Virial: hard Sphere Tree Parent Edge mem
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent Edge mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L20-L25
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L20-L25

import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereTreeParentEdge_mem {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k))
    (i : Fin (k - 1)) :
    hardSphereTreeParentEdge hT i ∈ T := by sorry
