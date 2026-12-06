-- Prove2me | Theorems.hex_0e.hex_ba.Thm_GlobalTheory_cartierDual_tangent_mod
-- name    : GlobalTheory.cartierDual_tangent_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:15.507341+00:00
-- url     : https://prove2.me/theorems/0ebaae68-aca3-5932-b020-2048c62c62f4
-- title:
--   Global Theory: cartier Dual tangent mod
-- statement:
--   The Global Theory construction uses the cartier Dual tangent mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualTangentModEqEvalAdditive.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualTangentModEqEvalAdditive.lean#L18-L37

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_58.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProjectiveDvdOfCoordDvdStatement
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualQuotientFormEqEvalStatement
import Definitions.hex_57.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualTangentModEqEvalAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.cartierDual_tangent_mod :
    ∀ (O A : Type) [CommRing O] [CommRing A] [Bialgebra O A] [Module.Finite O A] [Module.Projective O A] [Coalgebra.IsCocomm O A] (a : O) (u : Cot O (CartierDual O A) →ₗ[O] O ⧸ Ideal.span {a}), ∃ (b : A) (z : A ⊗[O] A), cobOne O A b = a • z ∧ ∀ φ : CartierDual O A, u (dUnit O φ) = Ideal.Quotient.mk _ (φ b) := by sorry
