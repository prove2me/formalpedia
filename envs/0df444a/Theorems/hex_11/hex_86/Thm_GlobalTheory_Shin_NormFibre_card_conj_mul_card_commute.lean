-- Prove2me | Theorems.hex_11.hex_86.Thm_GlobalTheory_Shin_NormFibre_card_conj_mul_card_commute
-- name    : GlobalTheory.Shin.NormFibre.card_conj_mul_card_commute
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:55:52.973189+00:00
-- url     : https://prove2.me/theorems/118619ac-7bc6-5a5c-9303-c574ecf9dfd0
-- title:
--   Norm Fibre: card conj mul card commute
-- statement:
--   The Norm Fibre construction uses the card conj mul card commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIsGaloisTwistedNormGLMulCardGL.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardIsGaloisTwistedNormGLMulCardGL.lean#L14-L29

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicPropertiesStatement
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnitsStatement
import Definitions.hex_8d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMapSurjectiveFiniteField
import Definitions.hex_56.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NormFibre

theorem GlobalTheory.Shin.NormFibre.card_conj_mul_card_commute {G : Type} [Group G] (g : G) :
    Nat.card {g' : G // IsConj g g'} * Nat.card {x : G // Commute x g} = Nat.card G := by sorry
