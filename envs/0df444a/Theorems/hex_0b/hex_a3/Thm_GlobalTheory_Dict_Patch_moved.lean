-- Prove2me | Theorems.hex_0b.hex_a3.Thm_GlobalTheory_Dict_Patch_moved
-- name    : GlobalTheory.Dict.Patch.moved
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:52:47.664115+00:00
-- url     : https://prove2.me/theorems/0ba3a394-2487-5463-b8ce-9744eabfaf44
-- title:
--   Patch: moved
-- statement:
--   The Patch construction uses the moved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticeDiagonalUnitaryPatchedStandard.lean#L115-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticeDiagonalUnitaryPatchedStandard.lean#L115-L137

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Patch
open GlobalTheory.SW.Base
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {n : ℕ}

theorem GlobalTheory.Dict.Patch.moved (d : Fin n → E) (hd : ∀ k, cc (d k) * d k = 1) (Λ : Lt E n) (hfg : Λ.FG)
    (hsd : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, IsIntegral ℤ (herm 1 x y)) :
    ∃ A : Lt E n, A.FG ∧ (∀ x, x ∈ A ↔ ∀ y ∈ A, IsIntegral ℤ (herm 1 x y)) ∧
      ∀ v, v ∈ A ↔ (fun k => cc (d k) * v k) ∈ Λ := by sorry
