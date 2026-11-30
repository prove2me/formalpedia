-- Prove2me | Theorems.hex_0b.hex_0d.Thm_GlobalTheory_residueField_localization_atPrime_isSepClosed_of_finiteType
-- name    : GlobalTheory.residueField_localization_atPrime_isSepClosed_of_finiteType
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:41.866463+00:00
-- url     : https://prove2.me/theorems/0b0d6000-c389-5177-8a83-4a3351d90358
-- title:
--   Global Theory: residue Field localization at Prime is Sep Closed of finite Type
-- statement:
--   The Global Theory construction uses the residue Field localization at Prime is Sep Closed of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldAtPrimeIsSepClosedOfFiniteType.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueFieldAtPrimeIsSepClosedOfFiniteType.lean#L5-L20

import Mathlib
import Definitions.hex_4f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldAtPrimeIsSepClosedOfFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.residueField_localization_atPrime_isSepClosed_of_finiteType :
    ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
      (P : Ideal B) [P.IsMaximal],
      IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime P)) := by sorry
