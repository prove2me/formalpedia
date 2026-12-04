-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.coeff_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:33:18.543877+00:00
-- url     : https://prove2.me/submissions/c95d1d0e-61fa-4e24-8042-590ea5fe88a3

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution (k : ℕ) (hk : k ≠ 0) (c : ℤ_[2]) :
    PowerSeries.coeff k (GlobalTheory.Cyc.cyc 2 ↥(OL Kb) c) = algebraMap ℤ_[2] ↥(OL Kb) (Ring.choose c k) := by
  rw [GlobalTheory.Cyc.cyc, map_sub, PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.coeff_one,
    if_neg hk, sub_zero, smul_eq_mul, mul_one]
end GlobalTheory.PZ.LTModel
