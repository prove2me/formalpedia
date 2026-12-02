-- Prove2me | Theorems.hex_1c.hex_85.Thm_GlobalTheory_KeyOriginNoeth_norm_finiteType
-- name    : GlobalTheory.KeyOriginNoeth.norm_finiteType
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:56:51.018266+00:00
-- url     : https://prove2.me/theorems/1c851e40-a36a-5d05-b80d-ab2c0a9a3698
-- title:
--   Key Origin Noeth: norm finite Type
-- statement:
--   The Key Origin Noeth construction uses the norm finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelTorsorOrigin.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianModelTorsorOrigin.lean#L74-L81

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsorModelFilteredColimitStatement
import Definitions.hex_c8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsorDescentDirectedUnionSubringStatement
import Definitions.hex_fe.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelTorsorOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginNoeth

theorem GlobalTheory.KeyOriginNoeth.norm_finiteType {T : Type} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] (S : Finset T) :
    Algebra.FiniteType ℤ (GlobalTheory.NormalApprox.norm S) := by sorry
