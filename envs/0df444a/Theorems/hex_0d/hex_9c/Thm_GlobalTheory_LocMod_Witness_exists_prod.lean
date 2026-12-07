-- Prove2me | Theorems.hex_0d.hex_9c.Thm_GlobalTheory_LocMod_Witness_exists_prod
-- name    : GlobalTheory.LocMod.Witness.exists_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:29:03.840497+00:00
-- url     : https://prove2.me/theorems/0d9c2330-6ad0-520d-b46e-365d62cfbc83
-- title:
--   Witness: exists prod
-- statement:
--   The Witness construction uses the exists prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L613-L631
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L613-L631

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem GlobalTheory.LocMod.Witness.exists_prod {X X' U U' : Type} [TopologicalSpace X] [TopologicalSpace X'] (T₁ : SB X →ₗ[ℂ] (U → ℂ))
    (T₂ : SB X' →ₗ[ℂ] (U' → ℂ)) (n₁ : T₁ ≠ 0) (n₂ : T₂ ≠ 0) : ∃ Λ : SB (X × X') →ₗ[ℂ] (U → U' → ℂ), Λ ≠ 0 ∧
      ∀ (Ξ₁ : SB X) (Ξ₂ : SB X') Ξ, (∀ q, Ξ.1 q = Ξ₁.1 q.1 * Ξ₂.1 q.2) → ∀ u v, Λ Ξ u v = T₁ Ξ₁ u * T₂ Ξ₂ v := by sorry
