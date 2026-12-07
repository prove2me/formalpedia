-- Prove2me | Theorems.hex_00.hex_ec.Thm_GlobalTheory_HoweR_Places_negT_mem
-- name    : GlobalTheory.HoweR.Places.negT_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:13:56.154766+00:00
-- url     : https://prove2.me/theorems/00ec8368-45e5-5e72-9447-6a391d058317
-- title:
--   Places: neg T mem
-- statement:
--   The Places construction uses the neg T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiPlaceStep.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiPlaceStep.lean#L43-L46

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedHighestWeightVectorQuadraticSubquotStatement
import Definitions.hex_04.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiPlaceStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.Places
variable {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.HoweR.Places.negT_mem (F : ι → ι → Module.End ℂ M) (H : Submodule ℂ M) (hF : ∀ a b, ∀ u ∈ H, F a b u ∈ H) :
    ∀ a b, ∀ u ∈ H, negT F a b u ∈ H := by sorry
