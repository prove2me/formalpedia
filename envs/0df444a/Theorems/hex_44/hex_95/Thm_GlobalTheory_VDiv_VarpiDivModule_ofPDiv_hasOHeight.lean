-- Prove2me | Theorems.hex_44.hex_95.Thm_GlobalTheory_VDiv_VarpiDivModule_ofPDiv_hasOHeight
-- name    : GlobalTheory.VDiv.VarpiDivModule.ofPDiv_hasOHeight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:12:47.128607+00:00
-- url     : https://prove2.me/theorems/4495d8c3-d607-45e7-bd00-f3eea3b0b2f2
-- title:
--   Varpi Div Module: of PDiv has OHeight
-- statement:
--   The Varpi Div Module construction uses the of PDiv has OHeight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L89-L91

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}

theorem GlobalTheory.VDiv.VarpiDivModule.ofPDiv_hasOHeight [Algebra ℤ_[p] S] (G : PDivGroup p S) (h : IsNilpotent (p : S)) :
    (ofPDiv p G h).HasOHeight G.height := by sorry
