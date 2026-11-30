-- Prove2me | Theorems.hex_34.hex_87.Thm_GlobalTheory_LatticePairSum_relIndex_stdLat
-- name    : GlobalTheory.LatticePairSum.relIndex_stdLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:12:54.303191+00:00
-- url     : https://prove2.me/theorems/348747bb-35c1-4e74-9683-c8a07e912863
-- title:
--   Lattice Pair Sum: rel Index std Lat
-- statement:
--   The Lattice Pair Sum construction uses the rel Index std Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumLatticePairsIndexRpowLe.lean#L170-L178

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

theorem GlobalTheory.LatticePairSum.relIndex_stdLat (H : AddSubgroup (Fin r → K)) :
    H.relIndex (stdLat O K r).toAddSubgroup =
      (H.comap (incl O K r).toAddMonoidHom).index := by sorry
