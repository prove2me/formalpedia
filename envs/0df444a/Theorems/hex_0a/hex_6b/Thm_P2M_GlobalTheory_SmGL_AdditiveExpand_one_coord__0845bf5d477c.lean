-- Prove2me | Theorems.hex_0a.hex_6b.Thm_P2M_GlobalTheory_SmGL_AdditiveExpand_one_coord__0845bf5d477c
-- name    : P2M_GlobalTheory_SmGL_AdditiveExpand_one_coord__0845bf5d477c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:56.567133+00:00
-- url     : https://prove2.me/theorems/0a6bfc52-b06c-577d-b8b8-7f2edec025fd
-- title:
--   P2 M Global Theory Sm GL Additive Expand one coord  0845bf5d477c: P2 M Global Theory Sm GL Additive Expand one coord  0845bf5d477c
-- statement:
--   The P2 M Global Theory Sm GL Additive Expand one coord  0845bf5d477c construction uses the P2 M Global Theory Sm GL Additive Expand one coord  0845bf5d477c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdditiveFamilyFunctionDeterminedConstituents.lean#L53-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdditiveFamilyFunctionDeterminedConstituents.lean#L53-L97

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_47.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdditiveFamilyFunctionDeterminedConstituents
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
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
open GlobalTheory.SmGL.AdditiveExpand
variable {G : Type} [Group G] [TopologicalSpace G]
variable (φ : SmRep G → ℕ∞) (h0 : ∀ B : SmRep G, Subsingleton B.V → φ B = 0)
  (hadd : ∀ (B B₁ B₂ : SmRep G) (ι : B₁.ρ.IntertwiningMap B.ρ) (p : B.ρ.IntertwiningMap B₂.ρ),
    Function.Injective ι → Function.Surjective p → (∀ u, p (ι u) = 0) →
      (∀ v, p v = 0 → ∃ u, ι u = v) → φ B = φ B₁ + φ B₂)
variable [IsTopologicalGroup G]
include h0 hadd

theorem P2M_GlobalTheory_SmGL_AdditiveExpand_one_coord__0845bf5d477c (B : SmRep G) (h : HasFiniteLength B.ρ) (T : Finset (IrrCl G))
    (hT : ∀ c ∉ T, jhMult c.rep.ρ B.ρ = 0) :
    φ B = ∑ c ∈ T, jhMult c.rep.ρ B.ρ * φ (SmRep.ofIrr c.rep) := by sorry

alias «GlobalTheory».«SmGL».«AdditiveExpand».«one_coord₂» := P2M_GlobalTheory_SmGL_AdditiveExpand_one_coord__0845bf5d477c
