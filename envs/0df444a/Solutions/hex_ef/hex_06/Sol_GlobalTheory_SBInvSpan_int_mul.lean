-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.int_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:00:18.076882+00:00
-- url     : https://prove2.me/submissions/23bfec48-b15a-4338-8554-40698690c1f8

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice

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
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p q : Type}
namespace GlobalTheory.SBInvSpan
theorem _root_.solution [Fintype p] {X : Matrix m p k} {Y : Matrix p q k} (hX : ∀ i j, X i j ∈ 𝒪[k])
    (hY : ∀ i j, Y i j ∈ 𝒪[k]) : ∀ i j, (X * Y) i j ∈ 𝒪[k] := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun l _ => mul_mem (hX i l) (hY l j)
end GlobalTheory.SBInvSpan
