-- Prove2me | Theorems.hex_16.hex_1a.Thm_DynApproxIdx_Main_indexed_errata_terminal_coordinates
-- name    : DynApproxIdx.Main.indexed_errata_terminal_coordinates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:16:21.233097+00:00
-- url     : https://prove2.me/theorems/161a2158-dffe-5e2e-8621-fea9722e555f
-- title:
--   Query-independent one-dimensional terminal coordinates for prefix edit distance
-- statement:
--   Assign terminal copies of each identifier fixed integer coordinates before seeing the pattern. Actual recursive errata queries return integer intervals whose incidences with those coordinates are nonempty exactly for identifiers matching within the edit budget. The number of incidences is exactly the projected output multiplicity, at most 3^k for a unique identifier.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 and Section 8.1, reduction to two-dimensional terminal ranges.

import Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates

namespace DynApproxIdx.Main
open DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataQueries PMEdits.Main

theorem indexed_errata_terminal_coordinates (k m : ℕ) (db : List Entry) (p : Word) (hp : p.length ≤ m) (id : ℕ) :
    let hits := axisHits (coords k m db id) (windows k m db p)
    (hits.Nonempty ↔ ∃ s, (id,s)∈db ∧ ∃ t ≤ s.length, ed p (s.take t) ≤ k) ∧
    hits.card=((locate k p db).flatMap output).count id ∧
    hits.card ≤ (db.map Prod.fst).count id * 3^k := by sorry
end DynApproxIdx.Main
