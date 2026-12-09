-- Prove2me | Theorems.hex_1d.hex_71.Thm_DynApproxIdx_Main_native_probe_catalog_slice_suffixes
-- name    : DynApproxIdx.Main.native_probe_catalog_slice_suffixes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T22:03:29.778582+00:00
-- url     : https://prove2.me/theorems/1d71cb30-7043-520f-82f8-674f460c46ea
-- title:
--   Compare two partially consumed physical catalog pieces in either orientation
-- statement:
--   Read two stored text-slice descriptors, skip the consumed portions, and compare the remaining pieces on the physical machine. Return both the exact common-prefix length and the chosen lexicographic-prefix Boolean. The bound includes loading the descriptors, searching the persistent parse directories, and the two ordinal-to-original-letter reads.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_53.hex_ff.Def_DynApproxIdx_Main_NativeCatalogProbes

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.ErrataDivergence

theorem native_probe_catalog_slice_suffixes (back strict:Bool) (x y:Slice) (u v a b h q σ:ℕ) (rs:List Round)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (pA:128 ≤ a) (pB:128 ≤ b) (pH:128 ≤ h)
    (af:a+5<cap σ) (bf:b+5<cap σ) (hf:h+5<cap σ) (ql:128 ≤ q) (headroom:q+19 ≤ h)
    (disA:a+5<h ∨ h+5<a) (disB:b+5<h ∨ h+5<b)
    (sA:s.mem 26=a) (sB:s.mem 30=b) (sH:s.mem 31=h) (su:s.mem 24=u) (sv:s.mem 25=v)
    (dep:s.mem 18=rs.length) (scratchptr:s.mem 37=q) (size:rs.length<cap σ)
    (da:atSlice s.mem a x) (db:atSlice s.mem b y) (fa:∀i∈words x,i<cap σ) (fb:∀i∈words y,i<cap σ)
    (hx:endpoint back x.doc.word.length x.start x.size) (hy:endpoint back y.doc.word.length y.start y.size) (hu:u ≤ x.size) (hv:v ≤ y.size)
    (A:Source (cap σ) q x.doc s.mem) (B:Source (cap σ) q y.doc s.mem)
    (directory:Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs):
    let pa:=(NativeCatalogSlice.view back x).drop u
    let kb:=(NativeCatalogSlice.view back y).drop v
    ∃n t,BEval (cap σ) (probe back strict) s n t ∧ n ≤ NativeCatalogProbes.work x y u v rs ∧
      t.mem 23=lcp pa kb ∧ t.mem 22=(if testKey strict pa kb then 1 else 0) ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀j,j∉NativeCatalogProbes.scratch → (j<h ∨ h+6 ≤ j) → (j<q+10 ∨ q+19 ≤ j) → t.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((probe back strict).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((probe back strict).emit.code pc) → Matches s (view st) →
        ∃ j,j ≤ ((probe back strict).emit.size+2)*n ∧ (run P ω st j).pc=pc+(probe back strict).emit.size ∧ Matches t (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
