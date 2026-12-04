-- Prove2me | solution 1 for GlobalTheory.Cyc.clAlg_clAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:21:13.119474+00:00
-- url     : https://prove2.me/submissions/57e6edd5-f9cd-423a-bdf9-3b3398f85cd1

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
theorem _root_.solution (S : Subalgebra ℤ_[l] (WCb l)) : clAlg (clAlg S) = clAlg S :=
  le_antisymm (fun x hx => mem_clAlg.2 fun k => by
    obtain ⟨y, hy, h⟩ := mem_clAlg.1 hx k
    obtain ⟨z, hz, h'⟩ := mem_clAlg.1 hy k
    exact ⟨z, hz, by convert h.add h' using 1; ring⟩) (le_clAlg _)
end GlobalTheory.Cyc
