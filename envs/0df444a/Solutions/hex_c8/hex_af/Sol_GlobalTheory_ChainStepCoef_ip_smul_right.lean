-- Prove2me | solution 1 for GlobalTheory.ChainStepCoef.ip_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:18:13.055126+00:00
-- url     : https://prove2.me/submissions/62e18549-2166-41ce-805b-5bdc2f7073e2

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpOmOm
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_7f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoricStatement
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntegralGLOfInParahoricDatumSupportMulBlockDiStatement
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumTorusIntegrandEqIndicatorStatement
import Definitions.hex_69.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasureParahoricDatumSupportStatement
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepChainStepMatrixCoefficientTwisted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ChainStepCoef
namespace GlobalTheory.ChainStepCoef
theorem _root_.solution {k : Type} [Field k] [MeasurableSpace k] (ν : Measure k) {m n : Type} [Fintype m] [Fintype n]
    (c : ℂ) (F G : Matrix m n k → ℂ) : ip ν F (fun x => c * G x) = starRingEnd ℂ c * ip ν F G := by
  unfold ip
  simp_rw [map_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring
end GlobalTheory.ChainStepCoef
