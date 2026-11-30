-- Prove2me | Theorems.hex_31.hex_26.Thm_GlobalTheory_DetEqv_OpenPart_descent
-- name    : GlobalTheory.DetEqv.OpenPart.descent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:00.232769+00:00
-- url     : https://prove2.me/theorems/3126352a-c73d-40a6-a0ee-9ee009802478
-- title:
--   Open Part: descent
-- statement:
--   The Open Part construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean#L204-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean#L204-L253

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DetEqv.OpenPart.descent {n : ℕ} (hV : VanishAt k n) {Y : Type} [TopologicalSpace Y] {m : ℕ} (hnm : n < m)
    (μ : kˣ →* ℂˣ) (hμ : ∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ))
    (L : SB ((Fin m → k) × (Y × Matrix (Fin n) (Fin m) k)) →ₗ[ℂ] ℂ)
    (hL : ∀ (c : Fin m → k) (g : GL (Fin m) k) (F F' : SB ((Fin m → k) × (Y × Matrix (Fin n) (Fin m) k))),
      (∀ u y R, (F' : (Fin m → k) × (Y × Matrix (Fin n) (Fin m) k) → ℂ) (u, y, R) =
        (F : (Fin m → k) × (Y × Matrix (Fin n) (Fin m) k) → ℂ)
          (c + u ᵥ* (g : Matrix (Fin m) (Fin m) k), y, R * (g : Matrix (Fin m) (Fin m) k))) →
      L F' = (μ (GeneralLinearGroup.det g) : ℂ) * L F) : L = 0 := by sorry
