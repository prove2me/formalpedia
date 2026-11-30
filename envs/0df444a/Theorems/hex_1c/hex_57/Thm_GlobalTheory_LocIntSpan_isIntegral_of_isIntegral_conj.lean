-- Prove2me | Theorems.hex_1c.hex_57.Thm_GlobalTheory_LocIntSpan_isIntegral_of_isIntegral_conj
-- name    : GlobalTheory.LocIntSpan.isIntegral_of_isIntegral_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:01.460869+00:00
-- url     : https://prove2.me/theorems/1c57e149-608c-594b-bdc0-8aed2a7b764d
-- title:
--   Loc Int Span: is Integral of is Integral conj
-- statement:
--   The Loc Int Span construction uses the is Integral of is Integral conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfIsIntegralConj.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfIsIntegralConj.lean#L41-L53

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_bb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfIsIntegralConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LocIntSpan

theorem GlobalTheory.LocIntSpan.isIntegral_of_isIntegral_conj {R A : Type} [CommRing R] [Ring A] [Algebra R A] (X : Aˣ) (y : A)
    (h : IsIntegral R (↑X * y * ↑X⁻¹)) : IsIntegral R y := by sorry
