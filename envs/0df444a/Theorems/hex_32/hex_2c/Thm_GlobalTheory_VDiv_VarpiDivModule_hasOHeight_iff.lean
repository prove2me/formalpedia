-- Prove2me | Theorems.hex_32.hex_2c.Thm_GlobalTheory_VDiv_VarpiDivModule_hasOHeight_iff
-- name    : GlobalTheory.VDiv.VarpiDivModule.hasOHeight_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:45:02.190019+00:00
-- url     : https://prove2.me/theorems/322cdf65-dbcf-4f33-b828-4e7e44a916f0
-- title:
--   Varpi Div Module: has OHeight iff
-- statement:
--   The Varpi Div Module construction uses the has OHeight iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L69-L72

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

theorem GlobalTheory.VDiv.VarpiDivModule.hasOHeight_iff [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (H : VarpiDivModule p O S) (n : ℕ) :
    H.HasOHeight n ↔ H.G.height = n * Module.finrank ℤ_[p] O := by sorry
