-- Prove2me | solution 1 for GlobalTheory.GJReg.regZ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:17.416297+00:00
-- url     : https://prove2.me/submissions/db5d4553-ceb2-4c25-8479-27677d36c6e4

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralEquivariantNonzeroStatement
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombinationStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAveragingLeftInvariantStatement
import Definitions.hex_c5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIdentityAnalyticContinuationStatement
import Definitions.hex_fa.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalZetaIntegralOneStatement
import Definitions.hex_16.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterNormalizedEquivariantFunction
import Theorems.hex_5c.hex_56.Thm_GlobalTheory_GJReg_Comb_ev_unit
import Theorems.hex_c7.hex_e1.Thm_GlobalTheory_GJReg_regZ_eq
import Theorems.hex_1d.hex_d0.Thm_GlobalTheory_KSplit_indicator_intM_mem_SB
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
noncomputable section
open GlobalTheory GlobalTheory.GJReg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k] {n : ℕ} {ν : kˣ →* ℂˣ}
namespace GlobalTheory.GJReg
theorem _root_.solution (hS : IsSmU ν) (hν : IsUnram ν) (z : ℂ) :
    regZ hS hν z ((intM k (Fin n) (Fin n)).indicator 1) = 1 := by
  rw [regZ_eq hS hν z indicator_intM_mem_SB (r := Comb.unit) (fun s hs => by rw [Comb.ev_unit, one_mul]),
    Comb.ev_unit]
end GlobalTheory.GJReg
