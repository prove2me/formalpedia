-- Prove2me | Theorems.hex_29.hex_6d.Thm_GlobalTheory_CommonQuot_hw_sup
-- name    : GlobalTheory.CommonQuot.hw_sup
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:41:14.043329+00:00
-- url     : https://prove2.me/theorems/296d3793-cc03-5ae3-817c-fb5ee4bbbdf6
-- title:
--   Common Quot: hw sup
-- statement:
--   The Common Quot construction uses the hw sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L98-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L98-L115

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem GlobalTheory.CommonQuot.hw_sup {a : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct a)
    (hwts : ∀ v, v ∈ ⨆ μ : Ix p q → ℚ, wtSub a μ) {μ : Ix p q → ℚ} {U W : Submodule ℂ V}
    [FiniteDimensional ℂ W] (sU : KStable a U) (sW : KStable a W) {v : V} (hv : v ∈ U ⊔ W)
    (h : v ∈ hwSub a μ) : ∃ y ∈ U, ∃ z ∈ W, y ∈ hwSub a μ ∧ z ∈ hwSub a μ ∧ y + z = v := by sorry
