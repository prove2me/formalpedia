-- Prove2me | Theorems.hex_1d.hex_b0.Thm_GlobalTheory_T_hopf_order_induction_injective
-- name    : GlobalTheory.T.hopf_order_induction_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:12:17.008129+00:00
-- url     : https://prove2.me/theorems/1db0b4b0-946e-5075-bfff-6800767ae4f5
-- title:
--   T: hopf order induction injective
-- statement:
--   The T construction uses the hopf order induction injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionInjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionInjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionInjective
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_order_induction_injective : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (H : Type) [CommGroup H] (ι : H →* T), Function.Injective ι → ∀ A : Subalgebra R (H → R), IsHopfOrder A → IsHopfOrder (indOrder ι A) := by sorry
