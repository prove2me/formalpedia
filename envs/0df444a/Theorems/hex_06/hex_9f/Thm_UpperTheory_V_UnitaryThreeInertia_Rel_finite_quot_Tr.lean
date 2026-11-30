-- Prove2me | Theorems.hex_06.hex_9f.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_finite_quot_Tr
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.finite_quot_Tr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:32:40.083172+00:00
-- url     : https://prove2.me/theorems/069fb1a3-a74f-576c-a4c7-853639466475
-- title:
--   Rel: finite quot Tr
-- statement:
--   The Rel construction uses the finite quot Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L86-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L86-L99

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.finite_quot_Tr {O σ : Type} [CommRing O] [Finite σ] (a : Ideal O) (N : ℕ) [Finite (O ⧸ a ^ N)] :
    Finite (MvPowerSeries σ O ⧸ Tr σ a N) := by sorry
