-- Prove2me | Theorems.hex_2c.hex_b0.Thm_HsVirial_norm_sub_le_walk_length
-- name    : HsVirial.norm_sub_le_walk_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:30.216218+00:00
-- url     : https://prove2.me/theorems/2cb0fa43-e823-56f4-9822-2afb4a03e9cc
-- title:
--   Hs Virial: norm sub le walk length
-- statement:
--   The Hs Virial construction uses the norm sub le walk length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L176-L200
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L176-L200

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.norm_sub_le_walk_length {V : Type*} {d : Nat} [Fintype V]
    {G : SimpleGraph V} {position : V → HSPosition d} {u v : V}
    (p : G.Walk u v)
    (hedge : ∀ e ∈ p.edges, hardSphereEdgeDistance position e < (1 : ℝ)) :
    ‖position u - position v‖ ≤ (p.length : ℝ) := by sorry
