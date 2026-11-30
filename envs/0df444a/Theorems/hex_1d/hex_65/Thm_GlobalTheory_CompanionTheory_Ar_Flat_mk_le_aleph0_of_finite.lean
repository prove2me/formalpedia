-- Prove2me | Theorems.hex_1d.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mk_le_aleph0_of_finite
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mk_le_aleph0_of_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:14.279296+00:00
-- url     : https://prove2.me/theorems/1d657954-85c6-46ba-ae89-a917d4a6955f
-- title:
--   Flat: mk le aleph0 of finite
-- statement:
--   The Flat construction uses the mk le aleph0 of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L9-L12

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.mk_le_aleph0_of_finite (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) :
    Cardinal.mk F ≤ Cardinal.aleph0 := by sorry
