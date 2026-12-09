-- Prove2me | Theorems.hex_18.hex_94.Thm_DynApproxIdx_Main_native_anchor_plane_erase
-- name    : DynApproxIdx.Main.native_anchor_plane_erase
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:19:09.788214+00:00
-- url     : https://prove2.me/theorems/18947c68-8576-5564-aea4-bddd1ad9855f
-- title:
--   Erase a stable point row from one decremental error-budget plane
-- statement:
--   Given a live point row in register 50, update the decremental rectangle table without external I/O. The live set loses precisely that row. Every other table, including its original anchor identifiers, is preserved in quadratic time in the height.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the prepared rectangle planes in the dynamic two-sided index.

import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations

theorem native_anchor_plane_erase :
    ∃D:ℕ,∀ (pts:Points) (active:Set ℕ) (i base bank σ w pc:ℕ) (s:NatState) (P:Program)
      (ω:ℕ→BitVec w) (st:Config w),active ⊆ {j | j<pts.length} → i∈active →
      AnchorPlaneOperations.Ready base bank s pts active → BoundedWords (pointWords pts) σ →
      BoundedWords (RROp.del i).words σ → base<cap σ → bank<cap σ →
      s.mem 59=base → s.mem 58=bank → s.mem 50=i →
      (8*(AnchorPlaneOperations.erase.degree+1))*Nat.clog 2 (σ+3) ≤ w →
      st.pc=pc → At P pc (AnchorPlaneOperations.erase.emit.code pc) → Matches s (view st) →
      ∃ (j:ℕ) (v:NatState), j ≤ D*(H pts.length)^2 ∧
        (run P ω st j).pc=pc+AnchorPlaneOperations.erase.emit.size ∧ Matches v (view (run P ω st j)) ∧
        AnchorPlaneOperations.Ready base bank v pts ((RROp.del i).apply active) ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀other,other≠bank → ∀a,v.mem (cell base other a)=s.mem (cell base other a)) ∧
        (∀h<j,¬IsCompleted P (run P ω st h)) ∧
        ∀h ≤ j,(run P ω st h).coinPos=st.coinPos ∧ usedCells (run P ω st h) ≤ usedCells st+h := by sorry
end DynApproxIdx.Main
