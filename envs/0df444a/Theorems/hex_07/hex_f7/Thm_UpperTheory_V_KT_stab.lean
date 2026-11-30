-- Prove2me | Theorems.hex_07.hex_f7.Thm_UpperTheory_V_KT_stab
-- name    : UpperTheory.V.KT.stab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:42.670509+00:00
-- url     : https://prove2.me/theorems/07f77e52-d5e0-5f50-9a0a-a09c09465e0e
-- title:
--   KT: stab
-- statement:
--   The KT construction uses the stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/ImportsAlt.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/ImportsAlt.lean#L8-L26

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_78.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Mink3
import Definitions.hex_28.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Stabfin
import Definitions.hex_c6.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_ImportsAlt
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

theorem UpperTheory.V.KT.stab :
    ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (p : ℕ),
    KH.StabLe (Gm L N) (Sx L N p) (3 ^ (dd L N * N)) := by sorry
