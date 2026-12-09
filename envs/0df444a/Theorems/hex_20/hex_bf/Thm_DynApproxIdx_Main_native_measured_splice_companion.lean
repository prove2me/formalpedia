-- Prove2me | Theorems.hex_20.hex_bf.Thm_DynApproxIdx_Main_native_measured_splice_companion
-- name    : DynApproxIdx.Main.native_measured_splice_companion
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:25:16.892452+00:00
-- url     : https://prove2.me/theorems/20bf57af-9ca2-5e0c-a524-e905c3e1c610
-- title:
--   Native rank-splice records support the existing raw-coordinate lookup
-- statement:
--   The two concrete nine-store callbacks reconstruct exact weighted leaf and parent records for the 13-word sequence representation. Assembling these local records gives precisely the measured tree used by the native raw-coordinate reader. The original balanced 2–3 shape and ordered run row contents are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fc.hex_67.Def_DynApproxIdx_Main_MeasuredSpliceCompanion

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_measured_splice_companion (R : ℕ) :
    leafCmd.room ∧ forkCmd.room ∧
    (∀ (B top C p : ℕ) (s : NatState) (k : OrderedNameTable.Key) (n : ℕ), SignatureArena.placed B R top s.mem p (.tip k n) →
      B<R → top ≤ C → base C p+10<R → s.mem 23=p → s.mem 24=base C p →
      Wrote R (base C p) (viewPtr C (s.mem (p+5))) (viewPtr C (s.mem (p+6))) leafCmd s (weighted (.tip k n))) ∧
    (∀ (B top C p ar : ℕ) (s : NatState) (a b : SignatureArena.Bin), SignatureArena.placed B R top s.mem p (.fork ar a b) →
      top ≤ C → base C top+10<R → s.mem 24=base C p → s.mem 25=base C (s.mem (p+5)) → s.mem 26=base C (s.mem (p+6)) →
      allRecords C s.mem s.mem (s.mem (p+5)) a → allRecords C s.mem s.mem (s.mem (p+6)) b →
      (∀ dim,weight dim (weighted (.fork ar a b))<R) →
      Wrote R (base C p) (viewPtr C (s.mem (p+5))) (viewPtr C (s.mem (p+6))) forkCmd s (weighted (.fork ar a b))) ∧
    (∀ (B top C p : ℕ) (src m : ℕ→ℕ) (t : SignatureArena.Bin), SignatureArena.placed B R top src p t → B<R → base C top+10<R →
      allRecords C src m p t → (∀dim,weight dim (weighted t)<R) → stored R m (viewPtr C p) (weighted t)) ∧
    (∀ (t : OrderedNameTable.Node),weighted (SignatureArena.encode t)=encode rowPayload (rowTree t) ∧
      (rowTree t).contents=t.contents.map (fun x=>decode x.1) ∧ ∀ h,MeasuredSequence.Good OrderedNameTable.orderOps h t →
      MeasuredSequence.Good IndexedAnchorRows.operations h (rowTree t)) ∧
    ∀ id r d side,decode (entry id r d side).1=(r,d) := by sorry

end DynApproxIdx.Main
