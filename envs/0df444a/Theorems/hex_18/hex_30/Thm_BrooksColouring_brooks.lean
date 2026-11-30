-- Prove2me | Theorems.hex_18.hex_30.Thm_BrooksColouring_brooks
-- name    : BrooksColouring.brooks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:10:28.446356+00:00
-- url     : https://prove2.me/theorems/1830b22c-9d8d-568a-b50f-ee84ad8c1801
-- title:
--   Brooks Colouring: brooks
-- statement:
--   **Brooks' theorem (1941).** A finite connected graph that is neither complete nor an odd
--   cycle can be coloured with as many colours as its maximum degree.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L42-L45
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L42-L45

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_98.hex_d2.Thm_BrooksTheorem_brooks

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BrooksColouring
variable {V : Type*}

theorem BrooksColouring.brooks [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hK : G ≠ ⊤) (hC : ∀ n, Odd n → IsEmpty (G ≃g cycleGraph n)) :
    G.Colorable G.maxDegree := by sorry
