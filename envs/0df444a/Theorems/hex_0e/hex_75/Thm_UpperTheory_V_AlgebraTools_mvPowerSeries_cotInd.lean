-- Prove2me | Theorems.hex_0e.hex_75.Thm_UpperTheory_V_AlgebraTools_mvPowerSeries_cotInd
-- name    : UpperTheory.V.AlgebraTools.mvPowerSeries_cotInd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:24.884679+00:00
-- url     : https://prove2.me/theorems/0e75a321-9c4e-450b-a731-d81a9def36d1
-- title:
--   Algebra Tools: mv Power Series cot Ind
-- statement:
--   The Algebra Tools construction uses the mv Power Series cot Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaMvpsCot.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaMvpsCot.lean#L14-L59

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_75.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotOfSpan
import Definitions.hex_b2.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PiSpanVariable
import Definitions.hex_62.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaMvpsCot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.mvPowerSeries_cotInd :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
      ∀ (σ : Type) [Fintype σ], IsRegularLocalRing (MvPowerSeries σ O) ∧
        ringKrullDim (MvPowerSeries σ O) = ((Fintype.card σ + 1 : ℕ) : WithBot ℕ∞) ∧
        CotInd (MvPowerSeries σ O) (fun o : Option σ => o.elim (MvPowerSeries.C ϖ) MvPowerSeries.X) := by sorry
