-- Prove2me | Theorems.hex_19.hex_8f.Thm_DynApproxIdx_Main_native_read_anchor_cursor
-- name    : DynApproxIdx.Main.native_read_anchor_cursor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:25:46.355861+00:00
-- url     : https://prove2.me/theorems/198fe82a-bc84-5c81-bfa5-c275d3173538
-- title:
--   Read the next stable text-anchor identifier from the rectangle cursor
-- statement:
--   A three-command native cursor returns the next original text-anchor identifier plus one, or zero at the end. It advances exactly once per returned row, preserves the complete result buffer and prepared plane, and uses no input or output.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the report-all subroutine and stable text-anchor lookup.

import Definitions.hex_a0.hex_47.Def_DynApproxIdx_Main_AnchorReportBuffer

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations DynApproxIdx.Main.AnchorReportBuffer

theorem native_read_anchor_cursor (pts:Points) (active:Set ℕ) (rows:List ℕ) (j base bank buf σ:ℕ) (s:NatState)
    (ready:AnchorPlaneOperations.Ready base bank s pts active) (saved:Saved base buf s rows)
    (valid:∀i∈rows,i<pts.length) (length:rows.length ≤ pts.length) (hw:BoundedWords (pointWords pts) σ)
    (bb:base<cap σ) (bk:bank<cap σ) (bf:buf<cap σ) (rb:s.mem 59=base) (rk:s.mem 58=bank) (rf:s.mem 60=buf)
    (cursor:s.mem 62=j) (limit:j ≤ rows.length) :
    ∃ (n:ℕ) (v:NatState),BEval (cap σ) AnchorReportBuffer.next s n v ∧ n ≤ 3 ∧
      v.mem 57=(rows[j]?.map (fun i=>(point pts i).2.2+1)).getD 0 ∧ v.mem 62=min (j+1) rows.length ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀i,i≠57 → i≠62 → v.mem i=s.mem i) ∧
      Saved base buf v rows ∧ AnchorPlaneOperations.Ready base bank v pts active ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(AnchorReportBuffer.next.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (AnchorReportBuffer.next.emit.code pc) →
        Matches s (view st) → ∃ k,k ≤ (AnchorReportBuffer.next.emit.size+2)*n ∧ (run P ω st k).pc=pc+AnchorReportBuffer.next.emit.size ∧
          Matches v (view (run P ω st k)) ∧ (∀i<k,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ k,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
