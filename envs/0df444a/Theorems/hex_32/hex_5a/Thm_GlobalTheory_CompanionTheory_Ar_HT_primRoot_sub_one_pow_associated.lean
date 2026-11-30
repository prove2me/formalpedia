-- Prove2me | Theorems.hex_32.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_HT_primRoot_sub_one_pow_associated
-- name    : GlobalTheory.CompanionTheory.Ar.HT.primRoot_sub_one_pow_associated
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:06:49.132292+00:00
-- url     : https://prove2.me/theorems/325ad886-9645-4b23-9cf6-7acb0a76d73c
-- title:
--   HT: prim Root sub one pow associated
-- statement:
--   The HT construction uses the prim Root sub one pow associated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PrimRootSubOnePowAssociated.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PrimRootSubOnePowAssociated.lean#L7-L21

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_4f.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PrimRootSubOnePowAssociated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT

theorem GlobalTheory.CompanionTheory.Ar.HT.primRoot_sub_one_pow_associated {O : Type*} [CommRing O] [IsDomain O] {p : ℕ}
    (hp : p.Prime) {ζ : O} (hζ : IsPrimitiveRoot ζ p) :
    Associated ((ζ - 1) ^ (p - 1)) (p : O) := by sorry
