-- Prove2me | Theorems.hex_32.hex_66.Thm_GlobalTheory_CuspFactor_isoGL_iff_sameFactor
-- name    : GlobalTheory.CuspFactor.isoGL_iff_sameFactor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:43:05.953971+00:00
-- url     : https://prove2.me/theorems/3266d595-ef5a-4fd0-a3a2-1cc35cabc124
-- title:
--   Cusp Factor: iso GL iff same Factor
-- statement:
--   The Cusp Factor construction uses the iso GL iff same Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L272-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L272-L290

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

theorem GlobalTheory.CuspFactor.isoGL_iff_sameFactor [Finite F] [Nontrivial V] [Nontrivial V'] {b b' : Fin r → ℕ}
    {σ : Representation ℂ (blockTri (κ := F) b) V} {σ' : Representation ℂ (blockTri (κ := F) b') V'} {c c' d d' : ℕ}
    {W : Type} [AddCommGroup W] [Module ℂ W] {W' : Type} [AddCommGroup W'] [Module ℂ W']
    {ρ : Representation ℂ (GL (Fin d) F) W} {ρ' : Representation ℂ (GL (Fin d') F) W'}
    (H : BlockProductIsomorphism.IsFactor b σ c ρ) (H' : BlockProductIsomorphism.IsFactor b' σ' c' ρ') :
    BlockProductIsomorphism.IsoGL ρ ρ' ↔ BlockEmbeddingFactors.SameFactor b σ c b' σ' c' := by sorry
