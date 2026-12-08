-- Prove2me | solution 2 for FourierJacobi.Analysis.coreAtCentral_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:08.213488+00:00
-- url     : https://prove2.me/submissions/90571637-a2bb-4d6a-9fe4-d7f3f792b383

import Definitions.hex_2c.hex_f9.Def_FourierJacobi_Analysis_ExplicitKernel
import Definitions.hex_d2.hex_de.Def_FourierJacobi_Measure_PaperMultiplicativeHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_66.hex_35.Def_FourierJacobi_Analysis_HaarKernel
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
attribute [local instance] FourierJacobi.Analysis._p2m_local_instance_d9a05d5624_103
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [BorelSpace K]
theorem solution (z : K) : Measurable (coreAtCentral K z) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coreAtCentral; first | fun_prop | continuity | measurability | simp_all | aesop)
