-- Prove2me | Theorems.hex_2c.hex_52.Thm_P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___comm_ce99f753a6bd
-- name    : P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___comm_ce99f753a6bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:36:11.19458+00:00
-- url     : https://prove2.me/theorems/2c5245a7-0f50-53ea-ada9-407559377f06
-- title:
--   P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   comm ce99f753a6bd: P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   comm ce99f753a6bd
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   comm ce99f753a6bd construction uses the P2 M Formalism L2 Formal Series Bounds Row Tie PKey Eig   comm ce99f753a6bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigA.lean#L93-L94

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_55.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigA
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
open RowTiePE0 RowTiePKey RowTiePProj
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___comm_ce99f753a6bd (x y : O) : K.ρ x * K.ρ y = K.ρ y * K.ρ x := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«RowTiePKeyEig».«ρ_comm» := P2M_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig___comm_ce99f753a6bd
