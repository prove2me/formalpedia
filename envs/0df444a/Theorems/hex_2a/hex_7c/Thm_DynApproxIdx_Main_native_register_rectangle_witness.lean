-- Prove2me | Theorems.hex_2a.hex_7c.Thm_DynApproxIdx_Main_native_register_rectangle_witness
-- name    : DynApproxIdx.Main.native_register_rectangle_witness
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:16:02.10868+00:00
-- url     : https://prove2.me/theorems/2a7c5ec0-7f1a-53c3-87af-39ee39463e14
-- title:
--   Register-only native rectangle witness lookup for hard pattern queries
-- statement:
--   A caller supplies four coordinates in registers 51 through 54. On return register 57 is zero exactly when the live rectangle is empty and otherwise contains one plus a live point identifier in the rectangle. All external input, output, heap words, and random-word position are preserved. Concrete ticks are quadratic in the primary tree height independently of the number of matches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, selecting a single live anchor without enumerating every match.

import Definitions.hex_0c.hex_b0.Def_DynApproxIdx_Main_RectangleWitnessRegister

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RectangleWitness

theorem native_register_rectangle_witness (pts:Points) (S:Set ℕ) (a b c d σ:ℕ) (s:NatState)
    (hw:BoundedWords (pointWords pts) σ) (bounds:BoundedWords (RROp.report a b c d).words σ)
    (ra:s.mem 51=a) (rb:s.mem 52=b) (rc:s.mem 53=c) (rd:s.mem 54=d) (layout:Layout s.mem pts S) :
    ∃ (n:ℕ) (hit:Option ℕ) (v:NatState),BEval (cap σ) localQuery s n v ∧ n ≤ 1+200*(H pts.length)^2 ∧
      v.input=s.input ∧ v.output=s.output ∧ Layout v.mem pts S ∧ (∀i,128 ≤ i → v.mem i=s.mem i) ∧
      v.mem 57=(hit.map Nat.succ).getD 0 ∧ (∀i,hit=some i → i ∈ inRect pts S a b c d) ∧
      (hit=none ↔ inRect pts S a b c d=∅) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(localQuery.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (localQuery.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (localQuery.emit.size+2)*n ∧ (run P ω st j).pc=pc+localQuery.emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
