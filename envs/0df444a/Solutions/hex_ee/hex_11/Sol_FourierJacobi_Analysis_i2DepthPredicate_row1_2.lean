-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:21.987644+00:00
-- url     : https://prove2.me/submissions/950c7fd9-e69f-47a2-bdc7-e68a6e5d7463

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 1 c ↔ (True) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
