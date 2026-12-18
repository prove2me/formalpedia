-- Prove2me | Theorems.hex_3e.hex_5f.Thm_DynApproxIdx_Main_static_errata_fast_layout
-- name    : DynApproxIdx.Main.static_errata_fast_layout
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T10:34:05.488861+00:00
-- url     : https://prove2.me/theorems/3e5ffd42-ee34-5bd1-ab71-2ecc74888c7b
-- title:
--   Static errata intervals with factorial search and multiplicity bounds
-- statement:
--   Prove exact interval answers for both Hamming and edit distance. For F = F 105 (log₂ N) k, valid dictionaries of n rows use at most nF terminal labels and F copies per identifier. The abstract traversal uses at most F routing steps and exact lookups, 7F child invocations and 2F output intervals. This is a combinatorial layout and traversal bound. It excludes preprocessing and machine instruction costs.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_dc.hex_63.Def_DynApproxIdx_Main_StaticFastLayout
open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.ErrataDivergence (Word)
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast

theorem DynApproxIdx.Main.static_errata_fast_layout :
  (∀ (edit : Bool) (k : ℕ) (r p : Word) (corpus : Corpus) (db : Dictionary),
    LayerOutput edit k r p corpus db (labels edit k (entries corpus db))
      (intervalsFor edit k p (entries corpus db))) ∧
  (∀ (edit : Bool) (k N id : ℕ) (db : List ErrataBuckets.Entry),
    db.length ≤ N → 2 ≤ N → k ≤ Nat.log 2 N →
    ((labels edit k db).count id : ℝ) ≤
      PairedResources.F 105 (Real.logb 2 N) k * ((db.map Prod.fst).count id : ℝ)) ∧
  (∀ (edit : Bool) (k N alphabet : ℕ) (corpus : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N alphabet corpus db →
    let xs := entries corpus db
    let lab := labels edit k xs
    let F := PairedResources.F 105 (Real.logb 2 N) k
    (lab.length : ℝ) ≤ F * db.length ∧
    (∀ id ∈ lab, ∃ h, (id,h) ∈ db) ∧
    (∀ id, ((terminalRanks lab id).length : ℝ) ≤ F) ∧
    ∀ r p : Word, let t := query edit k (p,xs)
                  let out := intervalsFor edit k p xs
                  LayerOutput edit k r p corpus db lab out ∧
                  (out.length : ℝ) ≤ 2*F ∧ (t.work : ℝ) ≤ F ∧ (t.calls : ℝ) ≤ 7*F) := by sorry
