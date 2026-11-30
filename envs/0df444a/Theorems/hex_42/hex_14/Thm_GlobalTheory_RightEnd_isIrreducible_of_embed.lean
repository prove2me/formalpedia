-- Prove2me | Theorems.hex_42.hex_14.Thm_GlobalTheory_RightEnd_isIrreducible_of_embed
-- name    : GlobalTheory.RightEnd.isIrreducible_of_embed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:43:20.367133+00:00
-- url     : https://prove2.me/theorems/4214aba8-40bb-5da7-b42d-ebe322642ae6
-- title:
--   Right End: is Irreducible of embed
-- statement:
--   The Right End construction uses the is Irreducible of embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L170-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L170-L201

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.RightEnd.isIrreducible_of_embed {ρ : Representation ℂ G V} (M : Subrepresentation ρ) (hM : IsCoatom M)
    (F : V →ₗ[ℂ] V ⧸ M.toSubmodule) (hF : Function.Injective F)
    (hi : ∀ g v, F (ρ g v) = ρ.quotient M.toSubmodule (fun g _ hv => M.apply_mem_toSubmodule g hv) g (F v)) :
    ρ.IsIrreducible := by sorry
