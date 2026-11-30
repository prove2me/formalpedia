-- Prove2me | solution 1 for GlobalTheory.T.tateTwistGenerator_tmul_order_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:38:58.607156+00:00
-- url     : https://prove2.me/submissions/63aa8fc0-6c1d-4f09-ba74-5d9b214d08e2

import Mathlib
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistGeneratorTmulOrderLocally
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistGeneratorTmulOrderLocallyStatement
import Theorems.hex_2a.hex_be.Thm_GlobalTheory_TwMulOrder_tw_mul_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (i j : ℤ) (W : Scheme.{0}) (ζ : Prim q Γ(W, ⊤)) (c : ℕ), c • (twGen i ζ ⊗ₜ[ULift.{1} (ZMod q)] twGen j ζ) = 0 → Loc W fun V _ => Nonempty V → q ∣ c := by
  first | (exact @GlobalTheory.TwMulOrder.tw_mul_order) | (exact GlobalTheory.TwMulOrder.tw_mul_order) | (intros; apply GlobalTheory.TwMulOrder.tw_mul_order  <;> assumption)
end _root_.GlobalTheory.T
