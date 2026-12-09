-- Prove2me | Theorems.hex_20.hex_81.Thm_DynApproxIdx_Main_interned_numeric_recompression
-- name    : DynApproxIdx.Main.interned_numeric_recompression
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:23:05.85622+00:00
-- url     : https://prove2.me/theorems/20814b5b-c65e-503c-8ad1-543b66b34867
-- title:
--   Execute shared parse compression using stable integer symbol handles
-- statement:
--   Run and half compression operate on integer handles and fixed-arity interning keys. They compute precisely the canonical symbolic run or half level. Previously assigned names stay valid, every new identifier denotes exactly one symbolic tree, and at most one new name per input token is needed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, bounded-word naming for recompression signatures.

import Definitions.hex_4c.hex_d8.Def_DynApproxIdx_Main_NumericParsePass

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence

theorem interned_numeric_recompression (t : Table) (L : List ParseSymbol) (model : models t L) (ids : List ℕ) (ss : List ParseSymbol)
    (rel : spells L ids ss) :
    (let z := pack t (runItems ids)
     ∃ L', L <+: L' ∧ models z.2 L' ∧ spells L' z.1 (runLevel ss) ∧ L'.length ≤ L.length+ids.length) ∧
    ∀ (side : ℕ → Bool) (S : Finset ParseSymbol), (∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) →
      let z := pack t (halfItems side ids)
      ∃ L', L <+: L' ∧ models z.2 L' ∧ spells L' z.1 (halfLevel S ss) ∧ L'.length ≤ L.length+ids.length := by sorry
end DynApproxIdx.Main
