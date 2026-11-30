-- Prove2me | Theorems.hex_36.hex_66.Thm_GlobalTheory_AdicSpan_exists_finset_isIntB_one_tmul
-- name    : GlobalTheory.AdicSpan.exists_finset_isIntB_one_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:38.731342+00:00
-- url     : https://prove2.me/theorems/3666b962-1b26-5e78-8757-e68d5ac2e58c
-- title:
--   Adic Span: exists finset is Int B one tmul
-- statement:
--   The Adic Span construction uses the exists finset is Int B one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyOneTmulAdicIntegralCoords.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyOneTmulAdicIntegralCoords.lean#L10-L26

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_46.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOneTmulAdicIntegralCoords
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
open GlobalTheory GlobalTheory.AdicSpan

theorem GlobalTheory.AdicSpan.exists_finset_isIntB_one_tmul (M : Type) [AddCommGroup M] [Module ℚ M] (κ : Type)
    (b : Module.Basis κ ℚ M) (x : M) :
    ∃ S : Finset (HeightOneSpectrum ℤ), ∀ v ∉ S, IsIntB v b ((1 : v.adicCompletion ℚ) ⊗ₜ[ℚ] x) := by sorry
