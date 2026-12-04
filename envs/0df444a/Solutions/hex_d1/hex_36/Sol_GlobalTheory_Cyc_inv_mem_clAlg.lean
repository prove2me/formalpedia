-- Prove2me | solution 1 for GlobalTheory.Cyc.inv_mem_clAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:36:21.064765+00:00
-- url     : https://prove2.me/submissions/cbfd0abe-e21b-496f-87ad-1c687c997b42

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open GlobalTheory GlobalTheory.Cyc
variable (l : ℕ) [Fact l.Prime]
open Series Completion
variable {l}
namespace GlobalTheory.Cyc
theorem _root_.solution {S : Subalgebra ℤ_[l] (WCb l)} {r w : WCb l} (hr : r ∈ S)
    (hw : (1 - l * r) * w = 1) : w ∈ clAlg S :=
  mem_clAlg.2 fun k => ⟨∑ i ∈ Finset.range k, (l * r) ^ i,
    S.sum_mem fun i _ => S.pow_mem (S.mul_mem (natCast_mem S l) hr) i, r ^ k * w, by
      have := mul_neg_geom_sum ((l : WCb l) * r) k
      rw [mul_pow] at this
      linear_combination (-w) * this + (∑ i ∈ Finset.range k, ((l : WCb l) * r) ^ i) * hw⟩
end GlobalTheory.Cyc
