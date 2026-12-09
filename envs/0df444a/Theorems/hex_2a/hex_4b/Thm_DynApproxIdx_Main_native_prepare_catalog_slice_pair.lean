-- Prove2me | Theorems.hex_2a.hex_4b.Thm_DynApproxIdx_Main_native_prepare_catalog_slice_pair
-- name    : DynApproxIdx.Main.native_prepare_catalog_slice_pair
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T22:02:03.461771+00:00
-- url     : https://prove2.me/theorems/2a4b1dce-f8b0-5f5b-bfa4-b6d4287650c8
-- title:
--   Prepare two immutable catalog slices for an oriented string comparison
-- statement:
--   A constant native fragment reads two immutable six-word slice descriptors, advances each by its consumed length in the proper direction, and installs the remaining lengths, comparison roots, parse directories, tag words and inverse alphabet tables. It preserves all heap outside a six-word caller area and all external input and output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading the immutable slice views of terminal keys.

import Definitions.hex_5e.hex_ab.Def_DynApproxIdx_Main_NativeCatalogSlice

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeAnchorKeyCompare

theorem native_prepare_catalog_slice_pair (back:Bool) (x y:Slice) (a b p u v σ:ℕ) (s:NatState)
    (pa:128 ≤ a) (pb:128 ≤ b) (ph:128 ≤ p) (af:a+5<cap σ) (bf:b+5<cap σ) (hf:p+5<cap σ)
    (ad:a+5<p ∨ p+5<a) (bd:b+5<p ∨ p+5<b)
    (aR:s.mem 26=a) (bR:s.mem 30=b) (hR:s.mem 31=p) (uR:s.mem 24=u) (vR:s.mem 25=v)
    (ar:atSlice s.mem a x) (br:atSlice s.mem b y) (ax:∀i∈words x,i<cap σ) (by_:∀i∈words y,i<cap σ)
    (hu:u ≤ x.size) (hv:v ≤ y.size) :
    ∃t,BEval (cap σ) (loadPair back) s 15 t ∧ t.mem 16=x.directory ∧ t.mem 17=y.directory ∧
      t.mem 42=x.tag ∧ t.mem 59=y.tag ∧ t.mem 19=position back x.start u ∧ t.mem 20=position back y.start v ∧
      t.mem 21=min (x.size-u) (y.size-v) ∧ Header p (x.size-u) (y.size-v) x.doc y.doc t.mem ∧
      t.input=s.input ∧ t.output=s.output ∧ (∀j,j∉NativeCatalogSlice.scratch → (j<p ∨ p+6 ≤ j) → t.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((loadPair back).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((loadPair back).emit.code pc) → Matches s (view st) →
        ∃ j,j ≤ 15*((loadPair back).emit.size+2) ∧ (run P ω st j).pc=pc+(loadPair back).emit.size ∧ Matches t (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
