-- Prove2me | solution 2 for FourierJacobi.Analysis.i2DepthPredicate_row5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:26.264997+00:00
-- url     : https://prove2.me/submissions/bd273fc0-aaa1-429f-92f4-9572c19e0f52

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
theorem solution (c : ℕ) : i2DepthPredicate 5 c ↔ (c = 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
