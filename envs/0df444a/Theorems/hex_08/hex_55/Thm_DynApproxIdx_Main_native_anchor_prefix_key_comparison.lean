-- Prove2me | Theorems.hex_08.hex_55.Thm_DynApproxIdx_Main_native_anchor_prefix_key_comparison
-- name    : DynApproxIdx.Main.native_anchor_prefix_key_comparison
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:56:18.378028+00:00
-- url     : https://prove2.me/theorems/08557493-ba42-56e6-add0-3299b24a1b1d
-- title:
--   Compare two forward or two reversed anchor-key slices on the native RAM
-- statement:
--   On two literal slices of arbitrary persistent text versions the native command returns the exact sorted-prefix-search Boolean and the common-prefix length. It handles both search endpoints, both directions, empty slices and unequal lengths, preserves the binary-search registers, and uses logarithmically many parse comparisons and at most two raw-symbol lookups.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, lexicographic comparisons of the two literal sides of anchored keys.

import Definitions.hex_e0.hex_b9.Def_DynApproxIdx_Main_NativeAnchorKeyCompare

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.ErrataDivergence

theorem native_anchor_prefix_key_comparison (back strict:Bool) (a b:Document) (σ q h x y da db ta tb l r:ℕ)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (rs:List NativeLiteralSliceEqual.Round) (s:NatState)
    (ql:128 ≤ q) (headroom:q+19<cap σ) (ha:128 ≤ h) (hf:h+5<cap σ) (guard:∀i,i ≤ 5 → h+i<q+10 ∨ q+19 ≤ h+i)
    (daFit:da<cap σ) (dbFit:db<cap σ) (depth:rs.length<cap σ)
    (input:NativePersistentLCE.Inputs s da db q ta tb rs.length l r (min x y))
    (p31:s.mem 31=h) (hdr:Header h x y a b s.mem) (A:Source (cap σ) q a s.mem) (B:Source (cap σ) q b s.mem)
    (sa:endpoint back a.word.length l x) (sb:endpoint back b.word.length r y)
    (directory:Directory (cap σ) q ta tb name inv s.mem da db (a.word.map ParseSymbol.letter) (b.word.map ParseSymbol.letter) rs):
    let pa:=(oriented back a.word l).take x
    let kb:=(oriented back b.word r).take y
    ∃n v,BEval (cap σ) (prefixCmp back strict) s n v ∧ n ≤ NativePersistentLCE.work (min x y) rs+4*(a.height+b.height)+18 ∧
      v.mem 22=(if testKey strict pa kb then 1 else 0) ∧ v.mem 23=lcp pa kb ∧ v.input=s.input ∧ v.output=s.output ∧
      (∀j,j∉NativePersistentLCE.scratch → j∉([7,22,38,39,46,48,56]:List ℕ) → (j<q+10 ∨ q+19 ≤ j) → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((prefixCmp back strict).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((prefixCmp back strict).emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ ((prefixCmp back strict).emit.size+2)*n ∧ (run P ω st j).pc=pc+(prefixCmp back strict).emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
