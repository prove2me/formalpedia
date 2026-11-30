-- Prove2me | Theorems.hex_30.hex_c2.Thm_GlobalTheory_T_order_surjects_matrix_algebra_mod_prime_power
-- name    : GlobalTheory.T.order_surjects_matrix_algebra_mod_prime_power
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:02:45.186129+00:00
-- url     : https://prove2.me/theorems/30c2a304-eec8-5387-a553-cd1ecf5ba808
-- title:
--   T: order surjects matrix algebra mod prime power
-- statement:
--   The T construction uses the order surjects matrix algebra mod prime power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderSurjectsMatrixAlgebraModPrimePowerStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderSurjectsMatrixAlgebraModPrimePowerStatement.lean#L7-L11

import Mathlib
import Definitions.hex_ea.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderSurjectsMatrixAlgebraModPrimePower
import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_22.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderSurjectsMatrixAlgebraModPrimePowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.order_surjects_matrix_algebra_mod_prime_power : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (w0 : Ideal (𝓞 D.F)) (r : ℕ), w0.IsMaximal →
    (p : 𝓞 D.F) ∈ w0 →
    ∃ φ : D.O →ₐ[𝓞 D.F] Matrix (Fin D.m) (Fin D.m) (𝓞 D.F ⧸ w0 ^ r), Function.Surjective φ ∧
      ∀ b, φ b = 0 → b ∈ (w0 ^ r) • (⊤ : Submodule (𝓞 D.F) D.O) := by sorry
