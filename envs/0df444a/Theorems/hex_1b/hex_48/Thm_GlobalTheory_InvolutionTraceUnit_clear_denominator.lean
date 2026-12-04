-- Prove2me | Theorems.hex_1b.hex_48.Thm_GlobalTheory_InvolutionTraceUnit_clear_denominator
-- name    : GlobalTheory.InvolutionTraceUnit.clear_denominator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:38:30.807111+00:00
-- url     : https://prove2.me/theorems/1b48ba5e-fc44-56d5-8c03-baaf509abd8f
-- title:
--   Involution Trace Unit: clear denominator
-- statement:
--   The Involution Trace Unit construction uses the clear denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L184-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L184-L209

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
variable {O E V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

theorem GlobalTheory.InvolutionTraceUnit.clear_denominator (L : Submodule O V) (y : V) (hy : y ∈ Submodule.span E (L : Set V)) :
    ∃ d : O, d ≠ 0 ∧ d • y ∈ L := by sorry
