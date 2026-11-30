-- Prove2me | Theorems.hex_05.hex_7e.Thm_ErdosRubinTaylor_choosable_of_not_gallai
-- name    : ErdosRubinTaylor.choosable_of_not_gallai
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:10.012296+00:00
-- url     : https://prove2.me/theorems/057e0c28-54a5-5ef6-b02d-04e71a3867c9
-- title:
--   Erdos Rubin Taylor: choosable of not gallai
-- statement:
--   **Direction (⇐) of Erdős–Rubin–Taylor**, for an arbitrary (nonempty) colour type.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ERTChoosable.lean#L160-L170
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ERTChoosable.lean#L160-L170

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}
variable [Fintype V]

theorem ErdosRubinTaylor.choosable_of_not_gallai {C : Type*} [Nonempty C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (S : Set V) (h3 : 3 ≤ S.ncard)
    (h2 : ∀ x ∈ S, (G.induce (S \ {x})).Connected)
    (hK : ¬ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hC : ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n))
    (L : V → Finset C) (hL : ∀ v, G.degree v ≤ (L v).card) :
    ∃ f : V → C, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by sorry
