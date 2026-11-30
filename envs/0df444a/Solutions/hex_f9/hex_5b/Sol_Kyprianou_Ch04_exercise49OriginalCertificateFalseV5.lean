-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49OriginalCertificateFalseV5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-26T16:11:40.347909+00:00
-- url     : https://prove2.me/submissions/9904d5b8-1bcd-47bb-b8fc-aa3df124110c

import Mathlib
import Theorems.hex_6a.hex_68.Thm_Kyprianou_Ch04_exercise49AdmissibleUniformModelV5
import Theorems.hex_52.hex_19.Thm_Kyprianou_Ch04_exercise49CounterexampleFromAdmissibleModelV3
import Definitions.hex_4c.hex_78.Def_Kyprianou_Ch04_Exercise4_9Certification
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_ef.hex_9e.Def_levy_foundations_compoundPoissonTripleGivenLevyMeasure
import Definitions.hex_01.hex_c6.Def_levy_foundations_exponent
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch04
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false
theorem solution
    : ¬ Kyprianou.Ch04.certificate_ex4_9_iii := by
  obtain ⟨P,X,T,b,hP,hX,hLaw,hBV,hDrift,hb,hNotSub,hInfinity⟩ := exercise49AdmissibleUniformModelV5
  letI : IsProbabilityMeasure P := hP
  exact exercise49CounterexampleFromAdmissibleModelV3 P X hX T hLaw hBV b hDrift hb hNotSub hInfinity
