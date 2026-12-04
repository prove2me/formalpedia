-- Prove2me | Theorems.hex_34.hex_d5.Thm_UpperTheory_V_Af_BA_sLat_smul
-- name    : UpperTheory.V.Af.BA.sLat_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:03:38.771489+00:00
-- url     : https://prove2.me/theorems/34d59735-24cb-58d2-a6ae-3d907a530585
-- title:
--   BA: s Lat smul
-- statement:
--   The BA construction uses the s Lat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean#L227-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean#L227-L229

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}

theorem UpperTheory.V.Af.BA.sLat_smul (σ : 𝓞 L →+* 𝓞 L) (g : Gm L N) (y : Lat L N) : sLat σ (g • y) = sGm N σ g • sLat σ y := by sorry
