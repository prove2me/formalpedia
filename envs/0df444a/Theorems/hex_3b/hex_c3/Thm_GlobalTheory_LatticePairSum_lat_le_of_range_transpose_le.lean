-- Prove2me | Theorems.hex_3b.hex_c3.Thm_GlobalTheory_LatticePairSum_lat_le_of_range_transpose_le
-- name    : GlobalTheory.LatticePairSum.lat_le_of_range_transpose_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:05:55.194031+00:00
-- url     : https://prove2.me/theorems/3bc395c2-e250-55a2-8d40-e29534444ec2
-- title:
--   Lattice Pair Sum: lat le of range transpose le
-- statement:
--   The Lattice Pair Sum construction uses the lat le of range transpose le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L264-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L264-L310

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
omit [IsDiscreteValuationRing O]

theorem GlobalTheory.LatticePairSum.lat_le_of_range_transpose_le (B : Matrix (Fin r) (Fin r) O) (hB : B.det ≠ 0)
    (g₀ g₁ : GL (Fin r) K) (A₀ A₁ : Matrix (Fin r) (Fin r) O)
    (h₀ : A₀.map (algebraMap O K) =
      ((g₀⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K))
    (h₁ : A₁.map (algebraMap O K) =
      ((g₁⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K))
    (hr : LinearMap.range A₁.transpose.mulVecLin ≤ LinearMap.range A₀.transpose.mulVecLin) :
    lat O K (g₀ : Matrix (Fin r) (Fin r) K) ≤ lat O K (g₁ : Matrix (Fin r) (Fin r) K) := by sorry
