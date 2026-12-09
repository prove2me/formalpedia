-- Prove2me | Theorems.hex_05.hex_e7.Thm_DynApproxIdx_Main_native_anchor_plane_witness
-- name    : DynApproxIdx.Main.native_anchor_plane_witness
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:19:15.768681+00:00
-- url     : https://prove2.me/theorems/05e77b63-5dab-5872-9016-8840022bd119
-- title:
--   Return a stable anchor identifier from one live error-budget plane
-- statement:
--   A caller passes four rectangle coordinates in registers 51 through 54. An actual native query returns zero or a stable text-anchor identifier plus one in register 57. It succeeds exactly when the selected plane has a live point in the rectangle, costs quadratic time in the tree height, and preserves every heap word and both external streams.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the prepared rectangle planes in the dynamic two-sided index.

import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations

theorem native_anchor_plane_witness (pts:Points) (active:Set ℕ) (a b c d base bank σ w pc:ℕ) (s:NatState) (P:Program)
    (ω:ℕ→BitVec w) (st:Config w) (ready:AnchorPlaneOperations.Ready base bank s pts active)
    (hw:BoundedWords (pointWords pts) σ) (bounds:BoundedWords (RROp.report a b c d).words σ)
    (baseFit:base<cap σ) (bankFit:bank<cap σ) (rBase:s.mem 59=base) (rBank:s.mem 58=bank)
    (ra:s.mem 51=a) (rb:s.mem 52=b) (rc:s.mem 53=c) (rd:s.mem 54=d)
    (wide:(8*(AnchorPlaneOperations.lookup.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (entry:st.pc=pc) (code:At P pc (AnchorPlaneOperations.lookup.emit.code pc)) (start:Matches s (view st)) :
    ∃ (j:ℕ) (hit:Option ℕ) (v:NatState),j ≤ (AnchorPlaneOperations.lookup.emit.size+2)*(3+200*(H pts.length)^2) ∧
      (run P ω st j).pc=pc+AnchorPlaneOperations.lookup.emit.size ∧ Matches v (view (run P ω st j)) ∧
      v.input=s.input ∧ v.output=s.output ∧ AnchorPlaneOperations.Ready base bank v pts active ∧
      v.mem 57=((hit.map (fun i=>(point pts i).2.2)).map Nat.succ).getD 0 ∧
      (∀i,hit=some i → i∈inRect pts active a b c d) ∧ (hit=none ↔ inRect pts active a b c d=∅) ∧
      (∀i,128 ≤ i → v.mem i=s.mem i) ∧
      (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i≤j,(run P ω st i).coinPos=st.coinPos := by sorry
end DynApproxIdx.Main
