-- Prove2me | Theorems.hex_30.hex_b3.Thm_GlobalTheory_T_exists_injective_baseChange_inf_restrictScalars_range_eq
-- name    : GlobalTheory.T.exists_injective_baseChange_inf_restrictScalars_range_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:22.159954+00:00
-- url     : https://prove2.me/theorems/30b30dde-2fa7-46ac-a1f3-153761a82225
-- title:
--   T: exists injective base Change inf restrict Scalars range eq
-- statement:
--   The T construction uses the exists injective base Change inf restrict Scalars range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeInfLatticeEqSubspaceStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeInfLatticeEqSubspaceStatement.lean#L6-L12

import Mathlib
import Definitions.hex_4a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeInfLatticeEqSubspace
import Mathlib
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeInfLatticeEqSubspaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_injective_baseChange_inf_restrictScalars_range_eq : ∀ {O V : Type} [CommRing O] [IsDomain O] [AddCommGroup V] [Module (FractionRing O) V] [Module O V]
    [IsScalarTower O (FractionRing O) V] (N : Submodule O V),
    Submodule.span (FractionRing O) (N : Set V) = ⊤ → ∀ (W : Submodule (FractionRing O) V),
    ∃ e : FractionRing O ⊗[O] ↥(N ⊓ W.restrictScalars O) →ₗ[FractionRing O] V,
      Function.Injective e ∧ LinearMap.range e = W ∧
      ∀ (c : FractionRing O) (x : ↥(N ⊓ W.restrictScalars O)), e (c ⊗ₜ[O] x) = c • (x : V) := by sorry
