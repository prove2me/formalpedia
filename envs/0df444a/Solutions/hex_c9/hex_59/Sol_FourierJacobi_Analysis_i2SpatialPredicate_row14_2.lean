-- Prove2me | solution 2 for FourierJacobi.Analysis.i2SpatialPredicate_row14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:18.944314+00:00
-- url     : https://prove2.me/submissions/4fdcc64d-594e-447e-97a6-3b383671a88b

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (p : ℤ × ℤ × ℤ) : i2SpatialPredicate 14 p ↔ (p.1 = -1 ∧ p.2.1 = -1 ∧ p.2.2 ≤ -2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
