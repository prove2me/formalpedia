-- Prove2me | Theorems.hex_05.hex_b5.Thm_DynApproxIdx_Main_indexed_short_window_occurrences
-- name    : DynApproxIdx.Main.indexed_short_window_occurrences
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:44.851655+00:00
-- url     : https://prove2.me/theorems/05b54ae5-f735-5a70-a06e-5f3237010126
-- title:
--   Named-index short-window matching with exact outputs and measured probe counts
-- statement:
--   Searching a clipped window of length at most m+3k in the two named fragment indexes returns exactly its occurrence starts, each once. The Hamming search makes at most (4k+1)(k+1) LCE calls, and edits use at most an additional factor 3^k. The actual number of binary-search comparisons is at most the number of LCE calls times ceil(log2(m+1)).
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 9, particularly the actual searches on the windows of length at most m+3k associated with two-sided rectangle records.

import Definitions.hex_37.hex_d1.Def_DynApproxIdx_Main_ShortWindowMatcher

namespace DynApproxIdx.Main

open DynApproxIdx.Main.ShortWindow DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE

theorem indexed_short_window_occurrences (ops : List FragmentPass) (P T : List ℕ) (k lo hi : ℕ) (κ : QKind)
    (hard : k < P.length) (narrow : hi-lo ≤ P.length+3*k) (names : List ParseSymbol)
    (coversP : ∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names)
    (coversT : ∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) :
    let A:=encode names (build (P.map ParseSymbol.letter) ops)
    let B:=encode names (build (T.map ParseSymbol.letter) ops)
    let rows:=trials κ A B P.length T.length k lo hi
    let out:=positions rows
    let visits:=(rows.map (fun r => r.2.lookups)).sum
    let probes:=(rows.map (fun r => r.2.probes)).sum
    out.Nodup ∧ out.toFinset=windowStarts k P T κ lo hi ∧
      rows.length ≤ 4*k+1 ∧
      visits ≤ (4*k+1)*((k+1)*(if canEdit κ then 3^k else 1)) ∧
      probes ≤ visits*Nat.clog 2 (P.length+1) := by sorry

end DynApproxIdx.Main
