-- Prove2me | Theorems.hex_18.hex_82.Thm_GlobalTheory_IntRowLattice_sum_gens
-- name    : GlobalTheory.IntRowLattice.sum_gens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:39:55.031843+00:00
-- url     : https://prove2.me/theorems/18820902-6de9-481a-b3d4-49ae0c8054c2
-- title:
--   Int Row Lattice: sum gens
-- statement:
--   The Int Row Lattice construction uses the sum gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L33-L35

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IntRowLattice.sum_gens {n d : ℕ} (X : Matrix (Fin n) (Fin d) k) (c : k) (f : Fin n ⊕ Fin d → 𝒪[k]) (j : Fin d) :
    (∑ s, f s • gens X c s) j = ∑ l, (f (Sum.inl l) : k) * X l j + c * (f (Sum.inr j) : k) := by sorry
