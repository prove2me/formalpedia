-- Prove2me | solution 1 for GlobalTheory.LeviCut.RankOnePf.rankOne_X_Y_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:20:28.121031+00:00
-- url     : https://prove2.me/submissions/51e79b8a-9158-40f0-aa41-f6c667e1d529

import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneProjectorWeightZeroInvariance
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut
open GlobalTheory.LeviCut.RankOnePf
variable {W : Type} [AddCommGroup W] [Module ℚ W]
namespace GlobalTheory.LeviCut.RankOnePf
theorem _root_.solution (X Y H : Module.End ℚ W) (hXY : ∀ w, X (Y w) = Y (X w) + H w)
    (hHY : ∀ w, H (Y w) = Y (H w) - (2 : ℚ) • Y w) (k : ℕ) (w : W) :
    X ((Y ^ (k + 1)) w) = (Y ^ (k + 1)) (X w) + ((k + 1 : ℕ) : ℚ) • (Y ^ k) (H w)
      - (((k + 1) * k : ℕ) : ℚ) • (Y ^ k) w := by
  induction k generalizing w with
  | zero => simp [hXY]
  | succ k ih =>
    have h1 : (Y ^ (k + 1 + 1)) w = (Y ^ (k + 1)) (Y w) := by
      rw [pow_succ Y (k + 1), Module.End.mul_apply]
    rw [h1, ih, hXY, hHY]
    simp only [map_add, map_sub, map_smul, pow_succ, Module.End.mul_apply]
    push_cast
    module
end GlobalTheory.LeviCut.RankOnePf
