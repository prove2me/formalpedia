-- Prove2me | Theorems.hex_19.hex_a4.Thm_GlobalTheory_RayFieldCompare_mem_of_primeElt
-- name    : GlobalTheory.RayFieldCompare.mem_of_primeElt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:18:15.970602+00:00
-- url     : https://prove2.me/theorems/19a46a7f-81f1-48c9-a250-88107fed7f47
-- title:
--   Ray Field Compare: mem of prime Elt
-- statement:
--   The Ray Field Compare construction uses the mem of prime Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ForallHeckeIdealIff.lean#L92-L99

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayFieldCompare.mem_of_primeElt (𝔪 : Ideal (𝓞 K)) (S : Subgroup (idealsPrimeTo 𝔪))
    (hS : ∀ 𝔭 h, primeElt 𝔪 𝔭 h ∈ S) : S = ⊤ := by sorry
