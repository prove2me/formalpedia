-- Prove2me | solution 1 for GlobalTheory.MomOne.exists_pair_and_isTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:02.949319+00:00
-- url     : https://prove2.me/submissions/b0ff2354-f77a-4979-9901-1a09219484a2

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImConjMulEqIntMulArea
import Definitions.hex_af.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsImagQuadOrderPairAndEvenTheta
import Theorems.hex_fd.hex_61.Thm_GlobalTheory_MomOne_ThetaZero_isOK_pair
import Theorems.hex_3e.hex_7b.Thm_GlobalTheory_MomOne_ThetaZero_G_eq
import Theorems.hex_91.hex_25.Thm_GlobalTheory_MomOne_ThetaZero_exists_isTh
import Theorems.hex_00.hex_49.Thm_GlobalTheory_IsHomothetic_G_eq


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
open GlobalTheory GlobalTheory.MomOne
namespace GlobalTheory.MomOne
theorem _root_.solution : ∀ d : ℕ, d.Prime → d % 16 = 7 → (∃ L : PeriodPair, IsOK d L ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = discr d) ∧ ∃ θ : ℂ → ℂ, IsTh d θ := by
  intro d hp h
  refine ⟨⟨ThetaZero.pair hp.pos, ThetaZero.isOK_pair hp.pos, ?_⟩, ThetaZero.exists_isTh (by omega)⟩
  have h2 := ThetaZero.G_eq (ThetaZero.isOK_pair hp.pos) (k := 2) (by norm_num)
  have h3 := ThetaZero.G_eq (ThetaZero.isOK_pair hp.pos) (k := 3) (by norm_num)
  unfold discr PeriodPair.g₂ PeriodPair.g₃
  rw [← h2, ← h3]
end GlobalTheory.MomOne
