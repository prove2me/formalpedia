-- Prove2me | Theorems.hex_16.hex_39.Thm_ErdosRubinTaylor_list_brooks
-- name    : ErdosRubinTaylor.list_brooks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:16:44.970957+00:00
-- url     : https://prove2.me/theorems/16394254-5ed8-5f47-9093-e9853f65811a
-- title:
--   Erdos Rubin Taylor: list brooks
-- statement:
--   **Brooks' theorem for lists (Vizing 1976; Erdős–Rubin–Taylor 1979).** A finite connected graph
--   that is neither complete nor an odd cycle can be properly coloured from any lists of at least
--   `Δ(G)` colours.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean#L74-L115
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean#L74-L115

module
public import Mathlib
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} [Fintype V]

theorem ErdosRubinTaylor.list_brooks {Color : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hK : G ≠ ⊤) (hC : ∀ n, Odd n → IsEmpty (G ≃g cycleGraph n))
    (L : V → Finset Color) (hL : ∀ v, G.maxDegree ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by sorry
