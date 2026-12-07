-- Prove2me | solution 1 for GlobalTheory.FockBridge.fockOp_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:41.98476+00:00
-- url     : https://prove2.me/submissions/514d1af8-6075-41f8-9877-e52650f49f6c

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Theorems.hex_98.hex_64.Thm_GlobalTheory_FockBridge_keeps_mul
import Theorems.hex_ed.hex_9f.Thm_GlobalTheory_FockBridge_indOp_mul
import Theorems.hex_21.hex_78.Thm_GlobalTheory_FockBridge_indOp_sub
import Theorems.hex_ed.hex_4b.Thm_GlobalTheory_FockBridge_atPl_mul
import Theorems.hex_5f.hex_82.Thm_GlobalTheory_FockBridge_fockOp_eq
import Theorems.hex_47.hex_42.Thm_GlobalTheory_FockBridge_atPl_sub
import Theorems.hex_a1.hex_f7.Thm_GlobalTheory_FockPair_pair_lie_commute
import Theorems.hex_13.hex_f8.Thm_GlobalTheory_RealLift_QuadFock_atPl_mul
import Theorems.hex_d3.hex_9f.Thm_GlobalTheory_TensIrr_atPl_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.FockBridge
variable {F : Type} [Field F] [NumberField F] {P : Type} [AddCommGroup P] [Module ℂ P] {p₁ q₁ r s : ℕ}
namespace GlobalTheory.FockBridge
theorem _root_.solution {q : Tens F p₁ q₁ r s →ₗ[ℂ] P} {w : InfinitePlace F} (hq : Function.Surjective q)
    (hK : ∀ Y, Keeps q (atPl w (fockAct2 p₁ q₁ r s Y))) (Y Z : Mat r s) :
    fockOp q w (Y * Z - Z * Y) = fockOp q w Y * fockOp q w Z - fockOp q w Z * fockOp q w Y := by
  rw [fockOp_eq hq hK, fockOp_eq hq hK, fockOp_eq hq hK, (GlobalTheory.FockPair.pair_lie_commute p₁ q₁ r s).2.1 Y Z,
    atPl_sub, atPl_mul, atPl_mul, indOp_sub hq (keeps_mul (hK Y) (hK Z)) (keeps_mul (hK Z) (hK Y)),
    indOp_mul hq (hK Y) (hK Z), indOp_mul hq (hK Z) (hK Y)]
end GlobalTheory.FockBridge
