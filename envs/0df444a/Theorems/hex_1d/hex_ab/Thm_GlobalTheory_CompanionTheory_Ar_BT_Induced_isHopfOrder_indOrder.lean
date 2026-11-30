-- Prove2me | Theorems.hex_1d.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_BT_Induced_isHopfOrder_indOrder
-- name    : GlobalTheory.CompanionTheory.Ar.BT.Induced.isHopfOrder_indOrder
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:36.609758+00:00
-- url     : https://prove2.me/theorems/1dab4818-cd55-5fcb-a2a5-7a56acd716ef
-- title:
--   Induced: is Hopf Order ind Order
-- statement:
--   The Induced construction uses the is Hopf Order ind Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionInjective.lean#L8-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionInjective.lean#L8-L194

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_4b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Induced

theorem GlobalTheory.CompanionTheory.Ar.BT.Induced.isHopfOrder_indOrder : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (H : Type) [CommGroup H] (ι : H →* T), Function.Injective ι → ∀ A : Subalgebra R (H → R), IsHopfOrder A → IsHopfOrder (indOrder ι A) := by sorry
