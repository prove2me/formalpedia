-- Prove2me | Theorems.hex_11.hex_d9.Thm_HsVirial_hardSphereTreeParentEdgeFinset_eq
-- name    : HsVirial.hardSphereTreeParentEdgeFinset_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:08.20447+00:00
-- url     : https://prove2.me/theorems/11d9a609-538f-5635-8038-54303735596c
-- title:
--   Hs Virial: hard Sphere Tree Parent Edge Finset eq
-- statement:
--   The Hs Virial construction uses the hard Sphere Tree Parent Edge Finset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L97-L102
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeEdges.lean#L97-L102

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

theorem HsVirial.hardSphereTreeParentEdgeFinset_eq {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (hT : T ∈ treeUniverse (V := Fin k)) :
    hardSphereTreeParentEdgeFinset hT = T := by sorry
