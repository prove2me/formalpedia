-- Prove2me | solution 1 for GlobalTheory.T.unramified_spherical_zeta_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:38:43.35076+00:00
-- url     : https://prove2.me/submissions/b813ad7e-5393-4dea-b3fc-0d6b576b1cff

import Mathlib
import Definitions.hex_21.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalZetaIntegralOne
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_fa.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedSphericalZetaIntegralOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_be.hex_7e.Thm_GlobalTheory_GJReg_kInd_mem_SB_and_gjZ_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
    [BorelSpace k] (n : ℕ) (ν : kˣ →* ℂˣ) (s : ℂ), IsUnram ν →
    kInd k n ∈ SB (Matrix (Fin n) (Fin n) k) ∧ gjZ ν s (kInd k n) = 1 := by
  first | exact @GlobalTheory.GJReg.kInd_mem_SB_and_gjZ_eq_one | exact GlobalTheory.GJReg.kInd_mem_SB_and_gjZ_eq_one | (intros; apply GlobalTheory.GJReg.kInd_mem_SB_and_gjZ_eq_one <;> assumption)
end _root_.GlobalTheory.T
