-- Prove2me | Theorems.hex_15.hex_11.Thm_GlobalTheory_Mem_Explicit_pre_hcW_injective
-- name    : GlobalTheory.Mem.Explicit.pre_hcW_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:22:32.150575+00:00
-- url     : https://prove2.me/theorems/15112a71-0eb7-563e-a0e5-61ae2ef994af
-- title:
--   Explicit: pre hc W injective
-- statement:
--   The Explicit construction uses the pre hc W injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FoundationsPrimeFact.lean#L294-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FoundationsPrimeFact.lean#L294-L301

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FoundationsPrimeFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Explicit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField GlobalTheory.Mem.Cert
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] {ζ a b : L} (hl : IsLayer (R0.e + 2) 571 599 ζ a b)

theorem GlobalTheory.Mem.Explicit.pre_hcW_injective : Function.Injective (pre hl).hcW := by sorry
