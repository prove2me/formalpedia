-- Prove2me | solution 1 for Airr_9CNBJ8.RateInheritanceDavies.RatQ.mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:34:21.411663+00:00
-- url     : https://prove2.me/submissions/dc02801f-001b-4c52-93fd-b1b5a3048e0e

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8
import Theorems.hex_20.hex_ae.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_mul_comm
import Theorems.hex_30.hex_3e.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_zero_mul

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem solution (x : RatQ) : x * 0 = 0 := by rw [mul_comm, zero_mul]
