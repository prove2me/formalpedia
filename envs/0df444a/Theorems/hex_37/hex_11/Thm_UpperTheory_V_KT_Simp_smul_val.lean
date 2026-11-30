-- Prove2me | Theorems.hex_37.hex_11.Thm_UpperTheory_V_KT_Simp_smul_val
-- name    : UpperTheory.V.KT.Simp.smul_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:41.987824+00:00
-- url     : https://prove2.me/theorems/3711dd48-9851-443a-879c-6c996fc7f891
-- title:
--   Simp: smul val
-- statement:
--   The Simp construction uses the smul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/SmulStrictMono.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/SmulStrictMono.lean#L227-L228

import Mathlib
import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}

theorem UpperTheory.V.KT.Simp.smul_val {p : ℕ} (g : Gm L N) (s : Simp L N p) (i : Fin (p + 1)) :
    (g • s).1 i = g • s.1 i := by sorry
