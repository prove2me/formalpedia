-- Prove2me | solution 1 for CVQKD.Amplitude.gaussianCoefficient_pos
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:25.481596+00:00
-- url     : https://prove2.me/submissions/f1d7036c-098b-45ba-8277-f8bd64ef2d1b

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos

noncomputable section

/-! Finite-frame reconstruction for the actual flagged-twirl canonical
purification and the original full normalized Gaussian family. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ComplexOrder
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1) :
    0 < deFinettiCoefficient n K η :=
  div_pos (normalizingMass_pos n hn hη0 hη1) (sub_pos.mpr herr)
