-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:07:44.808638+00:00
-- url     : https://prove2.me/submissions/d1a7ba4f-05b4-415b-887f-6e31543300af

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 21 p ↔ (p.1 ≤ 0 ∧ p.2.1 < -1 ∧ p.2.1 ≤ p.2.2 ∧ 2*p.2.2 = p.2.1-2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
