-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:34.590356+00:00
-- url     : https://prove2.me/submissions/ddfc77fa-1165-47c2-95a7-8a62136f232f

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 9 p ↔ (p.1 = 0 ∧ 0 ≤ p.2.1 ∧ -1 ≤ p.2.2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
