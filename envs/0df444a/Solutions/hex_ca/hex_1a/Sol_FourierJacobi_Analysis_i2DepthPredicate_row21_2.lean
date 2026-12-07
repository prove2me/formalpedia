-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row21
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:34.077634+00:00
-- url     : https://prove2.me/submissions/ec4e87bc-2c9b-482c-b865-e4cc040eae88

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 21 c ↔ (c = 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
