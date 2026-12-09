-- Prove2me | Theorems.hex_42.hex_06.Thm_DynApproxIdx_Main_native_rectangle_witness_search
-- name    : DynApproxIdx.Main.native_rectangle_witness_search
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:14:36.167767+00:00
-- url     : https://prove2.me/theorems/4206fbe7-cc28-5704-b16a-034b84a776a2
-- title:
--   Output-independent native orthogonal rectangle witness search
-- statement:
--   A relocatable word-RAM query on the maintained two-level range tree returns at most twice its height in live identifiers. Every returned identifier lies in the rectangle, and a nonempty rectangle supplies a witness. Runtime is quadratic in the tree height regardless of the total number of matches. The maintained data, coin cursor and input boundary have concrete execution guarantees.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, selecting a single live anchor without enumerating every match.

import Definitions.hex_15.hex_a8.Def_DynApproxIdx_Main_RectangleWitness

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RectangleWitness

theorem native_rectangle_witness_search (pts : Points) (S : Set ℕ) (a b c d σ w pc : ℕ) (st : Config w)
    (P : Program) (ω : ℕ → BitVec w) (s : NatState)
    (hw : BoundedWords (pointWords pts) σ) (bounds : BoundedWords (RROp.report a b c d).words σ)
    (input : s.input=[a,b,c,d]) (layout : Layout s.mem pts S)
    (wide : (8*(query.degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (entry : st.pc=pc) (code : At P pc (query.emit.code pc)) (start : Matches s (view st)) :
    ∃ (j : ℕ) (t : NatState) (out : List ℕ), j≤(query.emit.size+2)*(200*(H pts.length)^2) ∧
      (run P ω st j).pc=pc+query.emit.size ∧ Matches t (view (run P ω st j)) ∧
      t.input=[] ∧ Layout t.mem pts S ∧ t.output=s.output++out ∧
      Samples out (fun i => i ∈ inRect pts S a b c d) ∧ out.length≤2*H pts.length ∧
      (∀ i<j,¬ IsCompleted P (run P ω st i)) ∧ ∀ i≤j,(run P ω st i).coinPos=st.coinPos := by sorry
end DynApproxIdx.Main
