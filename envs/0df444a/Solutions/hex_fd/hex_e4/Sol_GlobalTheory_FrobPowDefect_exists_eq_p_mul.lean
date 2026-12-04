-- Prove2me | solution 1 for GlobalTheory.FrobPowDefect.exists_eq_p_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:33:27.553494+00:00
-- url     : https://prove2.me/submissions/fa3bdb1f-69ce-4bcf-b322-a2c5f8796c62

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubIn
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPowerStatement
import Definitions.hex_db.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmLevelOneDefectFrobeniusPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobPowDefect
namespace GlobalTheory.FrobPowDefect
theorem _root_.solution {B : Type} [CommRing B] (p : ℕ) {τ : Type} (w : MvPowerSeries τ B)
    (hw : ∀ α, coeff α w ∈ Ideal.span {(p : B)}) :
    ∃ w' : MvPowerSeries τ B, w = (p : MvPowerSeries τ B) * w' := by
  have h : ∀ α, ∃ b, coeff α w = (p : B) * b := fun α => Ideal.mem_span_singleton'.1 (hw α) |>.imp
    fun b hb => by rw [← hb, mul_comm]
  choose e he using h
  let w' : MvPowerSeries τ B := e
  refine ⟨w', ?_⟩
  ext α
  rw [← map_natCast (C (σ := τ) (R := B)) p, coeff_C_mul]
  exact he α
end GlobalTheory.FrobPowDefect
