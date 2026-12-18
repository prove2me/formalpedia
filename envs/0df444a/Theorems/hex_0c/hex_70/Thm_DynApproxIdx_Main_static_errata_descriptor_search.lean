-- Prove2me | Theorems.hex_0c.hex_70.Thm_DynApproxIdx_Main_static_errata_descriptor_search
-- name    : DynApproxIdx.Main.static_errata_descriptor_search
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:49:38.563905+00:00
-- url     : https://prove2.me/theorems/0c7002b6-af1b-526a-8fa4-ffa7d23e0fe2
-- title:
--   Descriptor comparison and zero-budget binary searches
-- statement:
--   The descriptor sort preserves the label sequence, including repeated identifiers. Two binary searches on this layout reproduce exactly the static zero-budget intervals. Bound the combined search probes and loop iterations in terms of the segment counts and log table size. The search bound excludes preprocessing, random-access implementation and native instruction costs.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_4d.hex_0b.Def_DynApproxIdx_Main_StaticDescriptorSearch
open DynApproxIdx.Main DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b

theorem DynApproxIdx.Main.static_errata_descriptor_search :
  (∀ (src : ℕ → List ℕ) (D E : Desc), Desc.Valid src D → Desc.Valid src E →
    (lexLeC src D E).1 = lexLe (Desc.word src D) (Desc.word src E) ∧
    (isPreC src D E).1 = isPre (Desc.word src D) (Desc.word src E) ∧
    (clsC src D E).1 = cls (Desc.word src D) (Desc.word src E)) ∧
  (∀ (src : ℕ → List ℕ) (D E : Desc),
    CostLe (lexLeC src D E).2 (D.length + E.length + 2) (2 * (D.length + E.length)) D.length ∧
    CostLe (isPreC src D E).2 (D.length + E.length) (D.length + E.length) D.length ∧
    CostLe (clsC src D E).2 (D.length + E.length + 2) (2 * (D.length + E.length)) D.length) ∧
  (∀ (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (m : ℕ),
    Desc.Valid src p → (∀ r ∈ T, Desc.Valid src r.2 ∧ r.2.length ≤ m) →
    let S := sortRowsD src T
    S.map Prod.fst = zeroLabD (rowsOf src T) ∧
    intervals (zeroLoK src p S).1 ((zeroHiK src p S).1 - (zeroLoK src p S).1) =
      zeroEmitD (Desc.word src p) (rowsOf src T) ∧
    (searchCost src p S).len = 0 ∧
    (searchCost src p S).probes ≤ 2 * ((Nat.log 2 T.length + 1) * (p.length + m + 2)) ∧
    (searchCost src p S).loops ≤ 2 * ((Nat.log 2 T.length + 1) * (3 * p.length + 2 * m))) := by sorry
