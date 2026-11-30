-- Prove2me | solution 1 for GlobalTheory.MomOne.Transfer.Tr.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:07:59.587506+00:00
-- url     : https://prove2.me/submissions/66ef511e-c3ef-40fe-b0a8-6c16fb315b55

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_c6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeriesStatement
import Definitions.hex_5f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXyStatement
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPointStatement
import Definitions.hex_cf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesShiftEqTranslate
import Theorems.hex_90.hex_a1.Thm_GlobalTheory_MomOne_Transfer_bdd_add
import Theorems.hex_08.hex_f8.Thm_GlobalTheory_MomOne_ChartXY_IntLt_add
import Theorems.hex_89.hex_17.Thm_GlobalTheory_MomOne_Shift_shiftS_add
import Theorems.hex_4d.hex_cb.Thm_GlobalTheory_MomOne_SmallTranslate_bdd_add
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Transfer
variable {q : ℕ} [Fact q.Prime]
variable {ι : ℂ ≃+* ℂ_[q]} {ℓ : ℂ_[q]⟦X⟧} {ζ : ℂ_[q]} {p : ℂ}
namespace GlobalTheory.MomOne.Transfer
namespace Tr
theorem _root_.solution (h0 : constantCoeff ℓ = 0) (hζ : ‖ζ - 1‖ < 1) {F G : ℂ → ℂ} (hF : Tr ι ℓ ζ p F)
    (hG : Tr ι ℓ ζ p G) : Tr ι ℓ ζ p (fun z => F z + G z) := by
  have h := (TaylorRead.hat_laws q ι ℓ h0).1
  obtain ⟨f1, f2, f3, f4⟩ := hF
  obtain ⟨g1, g2, g3, g4⟩ := hG
  refine ⟨f1.add g1, f2.add g2, ?_, ?_⟩
  · rw [(h _ _ f1 g1).1]; exact bdd_add f3 g3
  · rw [(h _ _ f1 g1).1, (h _ _ f2 g2).1, f4, g4, Shift.shiftS_add hζ f3 g3]
end Tr
end GlobalTheory.MomOne.Transfer
