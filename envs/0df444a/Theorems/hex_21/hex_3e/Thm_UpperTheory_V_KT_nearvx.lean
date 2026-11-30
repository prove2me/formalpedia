-- Prove2me | Theorems.hex_21.hex_3e.Thm_UpperTheory_V_KT_nearvx
-- name    : UpperTheory.V.KT.nearvx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:21:32.779704+00:00
-- url     : https://prove2.me/theorems/213ea35a-3f6c-5adf-a9c8-d83c65f506ea
-- title:
--   KT: nearvx
-- statement:
--   The KT construction uses the nearvx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Nearvx.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Nearvx.lean#L9-L26

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_e7.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_FiniteSubfamilySpansDual
import Definitions.hex_6e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvec
import Definitions.hex_9e.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cardsub
import Definitions.hex_d9.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder

theorem UpperTheory.V.KT.nearvx :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (A : Matrix (Fin N) (Fin N) (𝓞 L)), A.det ≠ 0 →
    (nearVx A).Finite ∧ (nearVx A).ncard ≤ ((2 * RR L N + 1) ^ dd L N + 1) ^ (dd L N * N) := by sorry
