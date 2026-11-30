-- Prove2me | Theorems.hex_2c.hex_5e.Thm_GlobalTheory_KummerTorsor_kummerTensorEvalAction_powerRatio
-- name    : GlobalTheory.KummerTorsor.kummerTensorEvalAction_powerRatio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:31.916357+00:00
-- url     : https://prove2.me/theorems/2c5e4bf5-385b-4d66-9637-d20136241952
-- title:
--   Kummer Torsor: kummer Tensor Eval Action power Ratio
-- statement:
--   The Kummer Torsor construction uses the kummer Tensor Eval Action power Ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean#L105-L117

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)

theorem GlobalTheory.KummerTorsor.kummerTensorEvalAction_powerRatio (c : L →₀ B) (hc : (c.sum fun f a => a • φ fun _ => f) = 1)
    (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1))) (j : ℕ) (hj : j ≤ n + 1) :
    ev φ ζ hζ g (T φ c j) = algebraMap B (Alg φ) (tw ζ g.toAdd ^ j) := by sorry
