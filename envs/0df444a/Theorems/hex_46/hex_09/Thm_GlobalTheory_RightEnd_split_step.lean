-- Prove2me | Theorems.hex_46.hex_09.Thm_GlobalTheory_RightEnd_split_step
-- name    : GlobalTheory.RightEnd.split_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:43:23.082681+00:00
-- url     : https://prove2.me/theorems/46099b7b-8306-58ba-b12b-e7989d83376b
-- title:
--   Right End: split step
-- statement:
--   The Right End construction uses the split step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L66-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L66-L112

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

theorem GlobalTheory.RightEnd.split_step {ρ : Representation ℂ G V} {σ : Representation ℂ G Y} (B A : Subrepresentation ρ)
    (φ : (subQuot B A).Equiv σ) (z : G) (hz : ∀ g, g * z = z * g) (c : ℂ) (hσ : ∀ y, σ z y = c • y)
    (q₁ q₂ : ℂ[X]) (h₁ : q₁.eval c ≠ 0) (h₂ : q₂.eval c ≠ 0)
    (k₁ : ∀ w ∈ A.toSubmodule, aeval (ρ z) q₁ w = 0) (k₂ : ∀ w, aeval (ρ z) q₂ w ∈ B.toSubmodule) :
    (∃ p : V →ₗ[ℂ] Y, (∀ g v, p (ρ g v) = σ g (p v)) ∧ Function.Surjective p) ∧
      ∃ s : Y →ₗ[ℂ] V, (∀ g y, s (σ g y) = ρ g (s y)) ∧ Function.Injective s := by sorry
