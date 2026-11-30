-- Prove2me | Theorems.hex_13.hex_6b.Thm_GlobalTheory_CuspFactor_factorSet_iff
-- name    : GlobalTheory.CuspFactor.factorSet_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:37:55.464436+00:00
-- url     : https://prove2.me/theorems/136b69f4-f95a-5ab5-813f-dc858d82a6f1
-- title:
--   Cusp Factor: factor Set iff
-- statement:
--   The Cusp Factor construction uses the factor Set iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L309-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L309-L324

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {V' : Type} [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.CuspFactor.factorSet_iff [Finite F] {b b' : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
    {σ' : Representation ℂ (blockTri (κ := F) b') V'}
    {d : ℕ → ℕ} {W : ℕ → Type} [∀ c, AddCommGroup (W c)] [∀ c, Module ℂ (W c)]
    {ρ : ∀ c, Representation ℂ (GL (Fin (d c)) F) (W c)}
    {d' : ℕ → ℕ} {W' : ℕ → Type} [∀ c, AddCommGroup (W' c)] [∀ c, Module ℂ (W' c)]
    {ρ' : ∀ c, Representation ℂ (GL (Fin (d' c)) F) (W' c)}
    (H : BlockProductIsomorphism.IsRegularCusp b σ d W ρ) (H' : BlockProductIsomorphism.IsRegularCusp b' σ' d' W' ρ') :
    ((∀ c ∈ Set.range b, ∃ c' ∈ Set.range b', BlockProductIsomorphism.IsoGL (ρ c) (ρ' c')) ∧
      (∀ c' ∈ Set.range b', ∃ c ∈ Set.range b, BlockProductIsomorphism.IsoGL (ρ c) (ρ' c'))) ↔ BlockEmbeddingFactors.SameFactorSet b σ b' σ' := by sorry
