-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:39.036493+00:00
-- url     : https://prove2.me/submissions/92e0ea99-f8f7-45b1-8a7d-c9dacd6d2c1f

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 5 p ↔ (1 ≤ p.1 ∧ p.2.1 < -2*p.1 ∧ p.1+p.2.1 ≤ p.2.2 ∧ 2*p.2.2 = p.2.1-2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
