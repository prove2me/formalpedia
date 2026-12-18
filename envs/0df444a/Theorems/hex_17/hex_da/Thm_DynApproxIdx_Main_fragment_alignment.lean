-- Prove2me | Theorems.hex_17.hex_da.Thm_DynApproxIdx_Main_fragment_alignment
-- name    : DynApproxIdx.Main.fragment_alignment
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:46:04.552424+00:00
-- url     : https://prove2.me/theorems/17da9ed2-86da-5545-ad2b-860411082e32
-- title:
--   Absolute parse-layer cuts delimit the retained compressed fragment
-- statement:
--   For a run or directed pair compression pass, take a valid half-open slice of the token list. Compute the two absolute compressed prefix cuts using the full left and right contexts. The right cut stays in bounds, and taking the compressed slice between the cuts after clamping the left cut to the right yields exactly the retained fragment, including when the two withheld edges overlap.
-- source:
--   Derived parse alignment identity used in the mission definitions FragmentOracleIndex and NativeFragmentSplit.

import Definitions.hex_26.hex_02.Def_DynApproxIdx_Main_FragmentOracleIndex
open DynApproxIdx.Main

theorem DynApproxIdx.Main.fragment_alignment (op : FragmentPass) (xs : List ParseSymbol) (l r : ℕ) (lo : l≤r) (hi : r≤xs.length) :
    let x := lookupLeftCut op xs l
    let y := lookupRightCut op xs r
    y ≤ (op.apply xs).length ∧
      layerSlice (op.apply xs) (min x y) y = retainedFragment op (layerSlice xs l r) := by sorry
