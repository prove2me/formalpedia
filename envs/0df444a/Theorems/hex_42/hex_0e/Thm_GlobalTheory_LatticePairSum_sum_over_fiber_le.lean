-- Prove2me | Theorems.hex_42.hex_0e.Thm_GlobalTheory_LatticePairSum_sum_over_fiber_le
-- name    : GlobalTheory.LatticePairSum.sum_over_fiber_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:00.937563+00:00
-- url     : https://prove2.me/theorems/420e7bf5-5329-5c16-b1e6-fa349dfd2bc7
-- title:
--   Lattice Pair Sum: sum over fiber le
-- statement:
--   The Lattice Pair Sum construction uses the sum over fiber le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L314-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L314-L346

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
variable [Finite (IsLocalRing.ResidueField O)]

theorem GlobalTheory.LatticePairSum.sum_over_fiber_le (σ : ℝ) (hσ : (r : ℝ) - 1 < σ) (B : Matrix (Fin r) (Fin r) O)
    (hB : B.det ≠ 0) (S : Finset (GL (Fin r) K))
    (hinj : ∀ g ∈ S, ∀ g' ∈ S, lat O K (g : Matrix (Fin r) (Fin r) K) =
      lat O K (g' : Matrix (Fin r) (Fin r) K) → g = g')
    (hS : ∀ g ∈ S, (lat O K (g : Matrix (Fin r) (Fin r) K)).comap (incl O K r) =
      LinearMap.range B.mulVecLin) :
    ∑ g ∈ S, (((stdLat O K r).toAddSubgroup.relIndex
        (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup : ℕ) : ℝ) ^ (-σ) ≤
      ∏ i ∈ Finset.range r,
        (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹ := by sorry
