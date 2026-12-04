-- Prove2me | solution 2 for GlobalTheory.LoopC.RowGlue.mem_of_mem_sup_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:43.695487+00:00
-- url     : https://prove2.me/submissions/0e2a0422-545b-48cc-b1c5-b8a23688766f

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_38.hex_29.Thm_GlobalTheory_LoopC_RowGlue_Mid_mid_eq
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_84.hex_51.Thm_GlobalTheory_LoopC_RowGlue_mem_sup_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) {v : (hS D).V} (hv : v ∈ Wb D)
    (h : v ∈ L ⊔ toO (hS D) F0.X) : v ∈ L := by
  have := ((mem_sup_X he hL v).1 h).2
  rwa [((mem_Wb D v).1 hv).mid_eq] at this
end GlobalTheory.LoopC.RowGlue
