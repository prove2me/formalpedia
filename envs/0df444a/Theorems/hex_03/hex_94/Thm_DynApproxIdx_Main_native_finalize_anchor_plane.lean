-- Prove2me | Theorems.hex_03.hex_94.Thm_DynApproxIdx_Main_native_finalize_anchor_plane
-- name    : DynApproxIdx.Main.native_finalize_anchor_plane
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:19:23.35555+00:00
-- url     : https://prove2.me/theorems/03941af7-faf5-52f3-a195-06de889b8be0
-- title:
--   Finalize an immutable anchor plane and its deletion-ready live set
-- statement:
--   The native builder transforms the generated physical rows into a complete, queryable decremental range tree in one selected table while retaining every original anchor identifier. All rows start live. Its time is bounded by a constant times one plus the point count times the logarithmic height, including the empty plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the prepared rectangle planes in the dynamic two-sided index.

import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations

theorem native_finalize_anchor_plane :
    ∃ B:ℕ,∀ (pts:Points) (base bank σ w pc:ℕ) (s:NatState) (P:Program)
      (ω:ℕ→BitVec w) (st:Config w),Rows base bank s.mem pts → BoundedWords (pointWords pts) σ →
      base<cap σ → bank<cap σ → s.mem 59=base → s.mem 58=bank →
      (8*((embedCmd prepare).degree+1))*Nat.clog 2 (σ+3) ≤ w →
      st.pc=pc → At P pc ((embedCmd prepare).emit.code pc) → Matches s (view st) →
      ∃ (j:ℕ) (q:NatState),j ≤ B*(pts.length+1)*H pts.length ∧ (run P ω st j).pc=pc+(embedCmd prepare).emit.size ∧
        Matches q (view (run P ω st j)) ∧ AnchorPlaneOperations.Ready base bank q pts {i | i<pts.length} ∧
        q.input=s.input ∧ q.output=s.output ∧ (∀other,other≠bank → ∀a,q.mem (cell base other a)=s.mem (cell base other a)) ∧
        (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧
          usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
