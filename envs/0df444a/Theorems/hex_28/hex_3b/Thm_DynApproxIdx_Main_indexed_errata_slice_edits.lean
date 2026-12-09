-- Prove2me | Theorems.hex_28.hex_3b.Thm_DynApproxIdx_Main_indexed_errata_slice_edits
-- name    : DynApproxIdx.Main.indexed_errata_slice_edits
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:22:05.032925+00:00
-- url     : https://prove2.me/theorems/283bbd9c-6203-52f6-9eae-ed844599ab98
-- title:
--   Execute errata dictionary and query corrections on substring handles
-- statement:
--   A finite edit on a slice list produces the exact dictionary copies, query corrections or single Hamming substitution used by the public search. Inserted letters use original document handles. Every output contains at most two more slices and remains valid. Dropping a prefix preserves its spelling and never increases the slice count.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 8, dictionary-first and query-first transformations and Hamming substitution.

import Definitions.hex_43.hex_1e.Def_DynApproxIdx_Main_ErrataSliceEdits

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataSliceLCE DynApproxIdx.Main.ErrataSliceEdits DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE

theorem indexed_errata_slice_edits (base : ℕ → Word) (ops : List FragmentPass) (names : List ParseSymbol)
    (coverage : ∀ i, ∀ s∈symbols (build ((base i).map ParseSymbol.letter) ops), s∈names)
    (ref w : View) (vr : ∀ x∈ref,valid base x) (vw : ∀ y∈w,valid base y) :
    let cmp := compareAt (indexOf ops names base) (fun i => (base i).length)
    let d := (scan cmp (ref.length+w.length) ref w).1
    let out := fun mode => edits mode d ref w
    (out .copies).map (spell base)=copies (spell base ref) (spell base w) ∧
    (out .patterns).map (spell base)=patterns (spell base ref) (spell base w) ∧
    (out .corrected).map (spell base)=SubstitutionErrata.corrected (spell base ref) (spell base w) ∧
    (∀ m, ∀ u∈out m, (∀ x∈u,valid base x) ∧ u.length ≤ w.length+2) ∧
    (∀ n, spell base (cut w n).2=(spell base w).drop n ∧ (cut w n).2.length ≤ w.length) := by sorry
end DynApproxIdx.Main
