-- Prove2me | Theorems.hex_03.hex_63.Thm_DynApproxIdx_Main_native_anchor_plane_row_append
-- name    : DynApproxIdx.Main.native_anchor_plane_row_append
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:17:04.703134+00:00
-- url     : https://prove2.me/theorems/036347f0-fd64-59a2-8dc6-4bc33a7636bd
-- title:
--   Append a coordinate pair and its stable anchor ID to an in-memory error-budget plane
-- statement:
--   A single fixed native fragment appends one generated coordinate pair and its stable dictionary identifier. It allocates exactly the next row of its x/y and insertion-order columns and writes the identifier into an independent side table. It returns the incremented row count without external input, output or random words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the physical point records of a two-sided dictionary.

import Definitions.hex_75.hex_ab.Def_DynApproxIdx_Main_AnchorPlaneRows

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows

theorem native_anchor_plane_row_append (pts:Points) (base bank x y id σ w pc:ℕ) (s:NatState) (P:Program)
    (ω:ℕ→BitVec w) (st:Config w) (rows:Rows base bank s.mem pts)
    (rbase:s.mem 59=base) (rbank:s.mem 58=bank) (xx:s.mem 51=x) (yy:s.mem 52=y) (ii:s.mem 53=id)
    (baseFit:base<cap σ) (bankFit:bank<cap σ) (countFit:pts.length<cap σ)
    (xFit:x<cap σ) (yFit:y<cap σ) (idFit:id<cap σ)
    (wide:(8*(writeRow.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (entry:st.pc=pc) (code:At P pc (writeRow.emit.code pc)) (start:Matches s (view st)) :
    let t:=install s base bank pts.length x y id
    ∃ j,j≤5*(writeRow.emit.size+2) ∧ (run P ω st j).pc=pc+writeRow.emit.size ∧ Matches t (view (run P ω st j)) ∧
      Rows base bank t.mem (pts++[(x,y,id)]) ∧ t.input=s.input ∧ t.output=s.output ∧
      (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos := by sorry
end DynApproxIdx.Main
