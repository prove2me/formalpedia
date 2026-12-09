-- Prove2me | Theorems.hex_34.hex_97.Thm_DynApproxIdx_Main_frozen_anchor_coordinate_shifts
-- name    : DynApproxIdx.Main.frozen_anchor_coordinate_shifts
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:34:10.814067+00:00
-- url     : https://prove2.me/theorems/34973752-8f9f-533b-be9e-e34c9f0cecfa
-- title:
--   Logarithmic update and lookup of stable frozen dictionary positions
-- statement:
--   Any sequence of one-letter right-suffix translations preserves identifier order and validity bits. Each edit traverses one tree path and each identifier reports its exact current position in one path. No assumption of distinct coordinates is needed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ff.hex_5f.Def_DynApproxIdx_Main_FrozenAnchorCoordinates

namespace DynApproxIdx.Main

open DynApproxIdx.Main.FrozenAnchorCoordinates DynApproxIdx.Main.MeasuredSequence

theorem frozen_anchor_coordinate_shifts (s : Store) (ok : Sound operations s) (xs : List (ℕ×Bool))
    (sorted : xs.Pairwise (fun a b=>a.1≤ b.1)) (source : flatten s=distances 0 xs) (edits : List (Bool×ℕ)) :
    let z:=shifts s edits
    Sound operations z.1 ∧ levels z.1=levels s ∧
    observed 0 (flatten z.1)=xs.map (fun d=>(moved edits d.1,d.2)) ∧
    z.2≤ edits.length*(levels s+1) ∧ levels s≤ Nat.clog 2 (xs.length+1) ∧
    ∀ q (valid : q< xs.length), (read z.1 q).1=(moved edits xs[q].1,xs[q].2) ∧ (read z.1 q).2=levels s+1 := by sorry

end DynApproxIdx.Main
