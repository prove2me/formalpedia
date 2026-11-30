-- Prove2me | solution 1 for GlobalTheory.LoopC.FrameDet.one_le_coefI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:06:15.419077+00:00
-- url     : https://prove2.me/submissions/1fb46776-3a07-44a4-9c77-c4233f4b2f98

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Theorems.hex_ca.hex_04.Thm_GlobalTheory_LoopC_FrameDet_coefI_eq
import Theorems.hex_b8.hex_c9.Thm_GlobalTheory_RealPlaces_absNorm_ddS
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_RealPlaces_one_le_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDet
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable (D : D7)
namespace GlobalTheory.LoopC.FrameDet
theorem _root_.solution (a : Fin (D.R.rS + 1)) : 1 ≤ coefI D a := by
  have h0 : ddS D ≠ 0 := fun e => by
    have := RealPlaces.absNorm_ddS D
    rw [e, map_zero, Rat.cast_zero] at this
    exact (pow_pos (one_pos.trans_le (RealPlaces.one_le_rdE D)) _).ne this
  have h1 : ddS D ≤ 1 := FractionalIdeal.coeIdeal_le_one
  rw [coefI_eq]
  exact (one_le_inv₀ (pow_pos (pos_iff_ne_zero.2 h0) _)).2 (pow_le_one₀ (FractionalIdeal.zero_le _) h1)
end GlobalTheory.LoopC.FrameDet
