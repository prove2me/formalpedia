-- Prove2me | Theorems.hex_27.hex_95.Thm_UpperTheory_V_U3_shape_cases
-- name    : UpperTheory.V.U3.shape_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:32:56.130832+00:00
-- url     : https://prove2.me/theorems/2795dea2-3961-45af-875e-1c65a07f8a9f
-- title:
--   U3: shape cases
-- statement:
--   The U3 construction uses the shape cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsCoordOfNotMatIrr.lean#L45-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsCoordOfNotMatIrr.lean#L45-L123

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_60.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjugateStarMatrix
import Definitions.hex_21.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MatGstar
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleMemOfDiagonal
import Definitions.hex_f7.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsCoordOfNotMatIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.shape_cases :
    ∀ {G κ : Type} [Group G] [Field κ] (η : G →* ℤˣ) (r : G →* GG 3 κ) (c g₁ : G), (2 : κ) ≠ 0 → HasMult η r → η c = -1 → η g₁ = 1 →
      Normalised c g₁ r → zeta c g₁ r ≠ 0 → TypeI η r ∨ Upper η r ∨ Lower η r ∨ TypeII η r := by sorry
