-- Prove2me | Theorems.hex_17.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_HT_mem_dual_one_iff_span_dualInt
-- name    : GlobalTheory.CompanionTheory.Ar.HT.mem_dual_one_iff_span_dualInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:01:25.812799+00:00
-- url     : https://prove2.me/theorems/176c5765-b4a7-458f-bc64-249edb81c9c3
-- title:
--   HT: mem dual one iff span dual Int
-- statement:
--   The HT construction uses the mem dual one iff span dual Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentGeneratorDualIntegral.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DifferentGeneratorDualIntegral.lean#L15-L31

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open scoped nonZeroDivisors
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.mem_dual_one_iff_span_dualInt (y : E) :
    y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ↔
      y ∈ Submodule.span ℤ (Set.range (dualInt E)) := by sorry
