-- Prove2me | Theorems.hex_0b.hex_97.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_expPt_eq
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePCEq.expPt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:05:08.430465+00:00
-- url     : https://prove2.me/theorems/0b976d3c-982e-429f-a46d-dd6a7360ec53
-- title:
--   Row Tie PCEq: exp Pt eq
-- statement:
--   The Row Tie PCEq construction uses the exp Pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqOf.lean#L73-L82

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_84.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartTop
import Definitions.hex_7d.hex_53.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqOf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds PartialDerivEval
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RowTiePCEq
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]

theorem Formalism.L2.FormalSeriesBounds.RowTiePCEq.expPt_eq {κ : Type} [Fintype κ] (X : RawChart C d I κ) (g : Fin 2) (i : κ) :
    X.expPt g i = upG g (X.expG g i) := by sorry
