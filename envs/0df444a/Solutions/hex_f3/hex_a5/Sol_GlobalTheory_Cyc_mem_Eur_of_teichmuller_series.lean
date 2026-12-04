-- Prove2me | solution 1 for GlobalTheory.Cyc.mem_Eur_of_teichmuller_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:34:34.836503+00:00
-- url     : https://prove2.me/submissions/b067ac7d-d686-4cbd-a0ec-c6c67f588723

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1c.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CyclotomicFrobeniusPowerSeriesXEqMulQuotient
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Theorems.hex_cc.hex_32.Thm_GlobalTheory_Cyc_clAlg_Eur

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
variable (io : PowerSeries ℤ_[l] →ₐ[ℤ_[l]] Ainf l)
variable {io}
variable (io)
namespace GlobalTheory.Cyc
theorem _root_.solution (a : ℕ → Cb l) (ha : ∀ n, ∃ d, 0 < d ∧ a n ^ l ^ d = a n) (x : WCb l)
    (hx : ∀ k, (l : WCb l) ^ k ∣ x - ∑ n ∈ Finset.range k, (l : WCb l) ^ n * WittVector.teichmuller l (a n)) :
    x ∈ Eur io := by
  rw [← clAlg_Eur]
  refine mem_clAlg.2 fun k => ⟨_, (Eur io).sum_mem fun n _ => ?_, hx k⟩
  obtain ⟨d, hd, h⟩ := ha n
  exact (Eur io).mul_mem ((Eur io).pow_mem (natCast_mem _ l) n) (teichmuller_mem_Eur io hd h)
end GlobalTheory.Cyc
