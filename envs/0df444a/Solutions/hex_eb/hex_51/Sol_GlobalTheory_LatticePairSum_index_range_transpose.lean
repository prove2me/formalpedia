-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.index_range_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:43:44.625254+00:00
-- url     : https://prove2.me/submissions/93f98970-d309-45b7-bc20-670b59ac574c

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_e3.hex_de.Thm_GlobalTheory_LatticePairSum_index_range_eq_pow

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution {r : ℕ} (A : Matrix (Fin r) (Fin r) O) (hA : A.det ≠ 0) :
    (LinearMap.range A.transpose.mulVecLin).toAddSubgroup.index =
      (LinearMap.range A.mulVecLin).toAddSubgroup.index := by
  obtain ⟨n, hn, hc⟩ := index_range_eq_pow A hA
  obtain ⟨m, hm, hd⟩ := index_range_eq_pow A.transpose (by rwa [Matrix.det_transpose])
  rw [Matrix.det_transpose, hn] at hm
  have : n = m := by exact_mod_cast hm
  rw [hc, hd, this]
end GlobalTheory.LatticePairSum
