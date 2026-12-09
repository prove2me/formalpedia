-- Prove2me | Theorems.hex_07.hex_77.Thm_DynApproxIdx_Main_native_context_after_measured_splice
-- name    : DynApproxIdx.Main.native_context_after_measured_splice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:27:22.592481+00:00
-- url     : https://prove2.me/theorems/077714b8-5892-5967-b831-08a2ac03a458
-- title:
--   Retained context reads consume the actual persistent measured-splice result
-- statement:
--   The linear-in-height word RAM returns exactly the compressed endpoint summary of the first or last requested number of parse symbols directly from the maintained row. Its input is the physical splice postcondition, and it modifies at most nine temporary data words without altering the input or output streams.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_75.hex_64.Def_DynApproxIdx_Main_PreparedParseContexts

namespace DynApproxIdx.Main

open DynApproxIdx.Main.PreparedParseContexts DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_context_after_measured_splice (op : FragmentPass) (rev : Bool) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (a : Arena)
    (top words q n : ℕ) (x : OrderedNameTable.Table) (done : Finset ℕ) :
    (PreparedParseContexts.program op rev).room ∧
    (Enough a → top+words ≤ a.limit → MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q → q+19<a.R → n<a.R →
    ∀s : NatState,NativeMeasuredSplice.Result (NativeParseInfo.kind op) a top words x done s →
    (∀t∈x,faithful op dec name (SignatureArena.encode t)) → s.mem 57=a.C → s.mem 60=q → s.mem 61=n →
    (∃ k d,BEval a.R (PreparedParseContexts.program op rev) s k d ∧ k ≤ elapsed x ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 39=0 ∧ accumulator a.R q d.mem (d.mem 40) (optionalSummary op name (slice rev (symbols dec x) n)) ∧
      ∀j,¬disturbed q j → d.mem j=s.mem j) ∧
    ∀ (σ w : ℕ),a.R=cap σ → 8*((PreparedParseContexts.program op rev).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((PreparedParseContexts.program op rev).emit.code pc) → Matches s (view c) →
      ∃ steps,steps ≤ ((PreparedParseContexts.program op rev).emit.size+2)*elapsed x ∧ let out:=run P ω c steps
        out.pc=pc+(PreparedParseContexts.program op rev).emit.size ∧ (out.mem 39).toNat=0 ∧
        accumulator a.R q (fun i=>(out.mem i).toNat) (out.mem 40).toNat (optionalSummary op name (slice rev (symbols dec x) n)) ∧
        out.input=c.input ∧ out.output=c.output ∧ (∀j,Outside 64 j → ¬disturbed q j → out.mem j=c.mem j) ∧
        (∀j,j<steps → ¬IsCompleted P (run P ω c j)) ∧ ∀ j ≤ steps,(run P ω c j).coinPos=c.coinPos) := by sorry

end DynApproxIdx.Main
