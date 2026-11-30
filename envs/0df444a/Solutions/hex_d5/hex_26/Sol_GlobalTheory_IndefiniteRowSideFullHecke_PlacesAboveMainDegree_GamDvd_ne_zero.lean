-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree.GamDvd.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:43.636183+00:00
-- url     : https://prove2.me/submissions/698826ea-a138-4171-b6fe-48447262e88f

import Mathlib
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_39.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BracketAbsoluteSums
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree
namespace GamDvd
theorem _root_.solution {D : D7} (h : GamDvd D) (u : D.what₂.Word) : (D.mem u).C.DGam ≠ 0 := by
  refine ne_zero_of_dvd_ne_zero ?_ (h u)
  unfold minkM Formalism.HermitianLatticeCounting.S6.minkowskiM
  refine Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_
  have := (Finset.mem_filter.1 hp).2
  exact this.ne_zero
end GamDvd
end GlobalTheory.IndefiniteRowSideFullHecke.PlacesAboveMainDegree
