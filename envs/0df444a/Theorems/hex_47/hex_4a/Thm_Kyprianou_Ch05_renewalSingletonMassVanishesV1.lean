-- Prove2me | Theorems.hex_47.hex_4a.Thm_Kyprianou_Ch05_renewalSingletonMassVanishesV1
-- name    : Kyprianou.Ch05.renewalSingletonMassVanishesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:06:47.696635+00:00
-- url     : https://prove2.me/theorems/474a0b13-d970-4041-91dc-cbcfe0fb2271
-- title:
--   Blackwell renewal limit forces vanishing singleton masses
-- statement:
--   Local finiteness and Blackwell interval convergence imply the mass of an individual level tends to zero as the level tends to infinity.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.renewalSingletonMassVanishesV1
    (U : Measure Real) (mu : Real) (hmu : 0 < mu)
    (hfinite : ∀ x : Real, U (Icc 0 x) ≠ ⊤)
    (h : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => (U (Ioc x (x+y))).toReal) atTop (nhds (y/mu))) :
    Tendsto (fun x : Real => (U {x}).toReal) atTop (nhds 0) := by sorry
