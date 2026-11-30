-- Prove2me | Theorems.hex_04.hex_15.Thm_UpperTheory_V_KT_orbnum
-- name    : UpperTheory.V.KT.orbnum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:11.273158+00:00
-- url     : https://prove2.me/theorems/0415da79-feba-5c2a-ba3c-c327b560cd64
-- title:
--   KT: orbnum
-- statement:
--   The KT construction uses the orbnum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Orbnum.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Orbnum.lean#L80-L92

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_41.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Orbnum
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

theorem UpperTheory.V.KT.orbnum :
    ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (p : ℕ), 1 ≤ N →
    orbBound L N p ≤ (2 * absD L * dd L N) ^ (12 * (p + 1) * dd L N ^ 3 * N) := by sorry
