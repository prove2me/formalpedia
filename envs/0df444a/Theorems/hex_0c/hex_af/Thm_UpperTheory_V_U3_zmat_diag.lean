-- Prove2me | Theorems.hex_0c.hex_af.Thm_UpperTheory_V_U3_zmat_diag
-- name    : UpperTheory.V.U3.zmat_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:35.812981+00:00
-- url     : https://prove2.me/theorems/0caf6882-eeba-4b92-b833-f946b0e95a13
-- title:
--   U3: zmat diag
-- statement:
--   The U3 construction uses the zmat diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ConjugateStarMatrix.lean#L20-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ConjugateStarMatrix.lean#L20-L54

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_60.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjugateStarMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.zmat_diag :
    ∀ {G R : Type} [Group G] [CommRing R] (r : G →* GG 3 R) (c g₁ : G), IsUnit (2 : R) → (r c).right = -1 → (r g₁).right = 1 → Normalised c g₁ r →
    zmat c g₁ r = Matrix.diagonal ![zeta c g₁ r, 0, -zeta c g₁ r] := by sorry
