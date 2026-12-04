-- Prove2me | Theorems.hex_1b.hex_65.Thm_GlobalTheory_TensSpanIrr_tensSpan_irr
-- name    : GlobalTheory.TensSpanIrr.tensSpan_irr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:03:37.811948+00:00
-- url     : https://prove2.me/theorems/1b65ae47-3737-5d0e-9c83-7bfe49b337cd
-- title:
--   Tens Span Irr: tens Span irr
-- statement:
--   The Tens Span Irr construction uses the tens Span irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean#L112-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean#L112-L158

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_0f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensSpanIrr
open GlobalTheory.RealLift GlobalTheory.KFixIrr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensSpanIrr.tensSpan_irr : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V Z : Type) [AddCommGroup V] [Module ℂ V]
    (A : ι → Z → Module.End ℂ V) (H : ι → Submodule ℂ V), (∀ w, FiniteDimensional ℂ (H w)) → (∀ w, H w ≠ ⊥) →
    (∀ w z, ∀ v ∈ H w, A w z v ∈ H w) →
    (∀ w (N : Submodule ℂ V), N ≤ H w → (∀ z, ∀ v ∈ N, A w z v ∈ N) → N = ⊥ ∨ N = H w) →
    ∀ N : Submodule ℂ (⨂[ℂ] _ : ι, V), N ≤ GlobalTheory.KFixIrr.tensSpan H →
      (∀ w z, ∀ T ∈ N, GlobalTheory.RealLift.atPl (V := fun _ : ι => V) w (A w z) T ∈ N) →
      N = ⊥ ∨ N = GlobalTheory.KFixIrr.tensSpan H := by sorry
