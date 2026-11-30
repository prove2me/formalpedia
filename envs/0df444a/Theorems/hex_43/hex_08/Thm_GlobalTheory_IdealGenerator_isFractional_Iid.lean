-- Prove2me | Theorems.hex_43.hex_08.Thm_GlobalTheory_IdealGenerator_isFractional_Iid
-- name    : GlobalTheory.IdealGenerator.isFractional_Iid
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:22.690536+00:00
-- url     : https://prove2.me/theorems/43082a18-d2dd-498b-9d8f-934ccc3dcf66
-- title:
--   Ideal Generator: is Fractional Iid
-- statement:
--   The Ideal Generator construction uses the is Fractional Iid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorCmDifferentIdealScaled.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorCmDifferentIdealScaled.lean#L121-L126

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators nonZeroDivisors
open GlobalTheory GlobalTheory.IdealGenerator

theorem GlobalTheory.IdealGenerator.isFractional_Iid (D : D7) (cc : Ideal (𝓞 D.host.K)) : IsFractional (𝓞 D.host.E)⁰ (Iid D cc) := by sorry
