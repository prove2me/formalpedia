-- Prove2me | solution 1 for GlobalTheory.Mem.exists_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:49:50.190479+00:00
-- url     : https://prove2.me/submissions/47e36f56-b5c1-48ce-a12e-f170d86648a5

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_74.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FoundationsPrimeFact
import Theorems.hex_15.hex_11.Thm_GlobalTheory_Mem_Explicit_pre_hcW_injective
import Theorems.hex_13.hex_ba.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem
theorem _root_.solution : ∃ B : GlobalTheory.Mem.Pre, Fintype.card B.Word = 2 ∧ Function.Injective B.hcW := by
  obtain ⟨L, _, _, ζ, a, b, hl⟩ := Formalism.TwoAdicCyclotomicDecomposition.layerExists (Formalism.BasicNotions.Examples₂.R0.e + 2) 571 599
  exact ⟨GlobalTheory.Mem.Explicit.pre hl, rfl, GlobalTheory.Mem.Explicit.pre_hcW_injective hl⟩
end GlobalTheory.Mem
