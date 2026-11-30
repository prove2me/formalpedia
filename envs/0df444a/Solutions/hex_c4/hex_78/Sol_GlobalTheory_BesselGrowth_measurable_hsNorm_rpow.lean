-- Prove2me | solution 1 for GlobalTheory.BesselGrowth.measurable_hsNorm_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:05:48.456288+00:00
-- url     : https://prove2.me/submissions/0d24d8c0-5380-44b2-972c-545aa34d8e62

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HilbertSchmidtNormSubmulInvGeOneStatement
import Definitions.hex_8a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrableStatement
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_39.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGrowthStabilizerUnipotent
import Theorems.hex_1f.hex_9f.Thm_GlobalTheory_BesselGrowth_continuous_hsNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory
open GlobalTheory.BesselGrowth
namespace GlobalTheory.BesselGrowth
theorem _root_.solution (k r : ℕ) (A : ℝ) :
    Measurable (fun x : Formalism.QuantumDeterminants.Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of x : Mx k r) ^ (-A)) :=
  (continuous_hsNorm k r).measurable.pow_const _
end GlobalTheory.BesselGrowth
