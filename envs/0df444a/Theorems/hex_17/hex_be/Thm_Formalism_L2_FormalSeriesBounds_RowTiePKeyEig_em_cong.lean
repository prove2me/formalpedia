-- Prove2me | Theorems.hex_17.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_em_cong
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.em_cong
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:03.497135+00:00
-- url     : https://prove2.me/theorems/17bea3db-737b-59e5-8f4a-f6cbd51e1eb1
-- title:
--   Row Tie PKey Eig: em cong
-- statement:
--   The Row Tie PKey Eig construction uses the em cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigB.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigB.lean#L30-L35

import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
import Definitions.hex_83.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyJointDef
import Definitions.hex_81.hex_34.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyTeichDef
import Definitions.hex_5f.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigB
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
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj GmExArith
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.em_cong (x : O) (a : ZMod d) : V.MM (K.em a (x ^ V.l ^ d - x)) := by sorry
