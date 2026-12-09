-- Prove2me | Theorems.hex_08.hex_43.Thm_DynApproxIdx_Main_prepare_static_errata_catalogs
-- name    : DynApproxIdx.Main.prepare_static_errata_catalogs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:12:32.800551+00:00
-- url     : https://prove2.me/theorems/08437897-ee62-5e2d-b968-8ecaf94b44e4
-- title:
--   Finite query-independent terminal catalogs for recursive edit searching
-- statement:
--   From the input labeled words, a budget and a maximum pattern length, construct a finite family of terminal catalogs before seeing any query. Every catalog used in every terminal interval returned by the grouped recursive search on any admissible query belongs to this precomputed family.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction of the static terminal collections used in range reporting.

import Definitions.hex_55.hex_8c.Def_DynApproxIdx_Main_StaticTerminalCatalogs

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataQueries DynApproxIdx.Main.StaticCatalogs

theorem prepare_static_errata_catalogs (k m : ℕ) (db : List Entry) :
    ∀ p : Word, p.length ≤ m → ∀ s∈locate k p db, s.catalog ∈ prepare k m db := by sorry
end DynApproxIdx.Main
