-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.bd_of_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:10.775946+00:00
-- url     : https://prove2.me/submissions/50e14105-d420-4b6d-8f04-0535670f5711

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
import Theorems.hex_30.hex_88.Thm_GlobalTheory_MomOne_SmallTranslate_intLt_add
import Theorems.hex_4f.hex_6a.Thm_GlobalTheory_MomOne_SmallTranslate_intLt_mul
import Theorems.hex_92.hex_53.Thm_GlobalTheory_MomOne_SmallTranslate_intLt_C
import Theorems.hex_1e.hex_17.Thm_GlobalTheory_MomOne_SmallTranslate_intLt_succ_mul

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution (W : WeierstrassCurve ℂ_[q]) (h1 : ‖W.a₁‖ ≤ 1) (h2 : ‖W.a₂‖ ≤ 1)
    (h3 : ‖W.a₃‖ ≤ 1) (h4 : ‖W.a₄‖ ≤ 1) (h6 : ‖W.a₆‖ ≤ 1) {u w : ℂ_[q]⟦X⟧} (hu : Bd 1 u)
    (hu0 : constantCoeff u = 0) (hw0 : constantCoeff w = 0)
    (h : w = MvPolynomial.aeval ![u, w] (Peq W)) : Bd 1 w := by
  have e : w = u * u * u + w * (C W.a₁ * u + C W.a₂ * (u * u) + C W.a₃ * w + C W.a₄ * (u * w)
      + C W.a₆ * (w * w)) := by
    refine h.trans ?_
    have hC : ∀ a : ℂ_[q], algebraMap ℂ_[q] ℂ_[q]⟦X⟧ a = C a := fun _ => rfl
    simp [Peq, hC]
    ring
  have hU : ∀ n, IntLt n u := fun n m _ => hu m
  have key : ∀ n, IntLt n w := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      rw [e]
      refine intLt_add (intLt_mul (intLt_mul (hU _) (hU _)) (hU _)) (intLt_succ_mul ih ?_ hw0 ?_)
      · exact intLt_add (intLt_add (intLt_add (intLt_add (intLt_mul (intLt_C h1) (hU _))
          (intLt_mul (intLt_C h2) (intLt_mul (hU _) (hU _)))) (intLt_mul (intLt_C h3) ih))
          (intLt_mul (intLt_C h4) (intLt_mul (hU _) ih))) (intLt_mul (intLt_C h6) (intLt_mul ih ih))
      · simp [hu0, hw0]
  exact fun n => key (n + 1) n (Nat.lt_succ_self n)
end GlobalTheory.MomOne.SmallTranslate
