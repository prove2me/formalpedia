-- Prove2me | Theorems.hex_19.hex_a2.Thm_GlobalTheory_Col_Model_trOp_phi
-- name    : GlobalTheory.Col.Model.trOp_phi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:47.803802+00:00
-- url     : https://prove2.me/theorems/19a23ed6-ed01-5d59-861c-3ac2fb56033c
-- title:
--   Model: tr Op phi
-- statement:
--   The Model construction uses the tr Op phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L342-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L342-L345

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
variable [IsAdicComplete (Ideal.span {(p : R)}) R]

theorem GlobalTheory.Col.Model.trOp_phi (hu : (p : R) ∈ nonunits R) (g : PowerSeries R) : trOp p (phi p hp.out.pos g) = p • g := by sorry
