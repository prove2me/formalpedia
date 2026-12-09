-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.probe_n0_kls_markPiSystem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:20:58.657377+00:00
-- url     : https://prove2.me/submissions/8c6d8f76-ac82-4b2e-bc6b-596940978318

import Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

theorem solution :
    IsPiSystem (LevyStochCalc.Poisson.markPiSystem ℝ) :=
  LevyStochCalc.Poisson.isPiSystem_markPiSystem
