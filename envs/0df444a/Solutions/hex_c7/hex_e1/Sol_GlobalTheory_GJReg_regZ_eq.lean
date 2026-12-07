-- Prove2me | solution 1 for GlobalTheory.GJReg.regZ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:49:50.27831+00:00
-- url     : https://prove2.me/submissions/f03e1a8c-78ed-4392-8310-c228f4f1755e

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
import Theorems.hex_2d.hex_78.Thm_GlobalTheory_GJReg_rep_unique
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep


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
theorem _root_.solution (hS : IsSmU ν) (hν : IsUnram ν) (z : ℂ) {φ : Matrix (Fin n) (Fin n) k → ℂ}
    (hφ : φ ∈ SB (Matrix (Fin n) (Fin n) k)) {r : Comb k n} (hr : IsRep ν φ r) : regZ hS hν z φ = r.ev ν z := by
  rw [regZ, dif_pos hφ]
  exact rep_unique hS hν (Classical.choose_spec (exists_rep hS hν hφ)) hr z
end GlobalTheory.GJReg
