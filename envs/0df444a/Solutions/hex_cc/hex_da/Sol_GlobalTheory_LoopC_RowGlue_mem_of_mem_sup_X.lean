-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.mem_of_mem_sup_X
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:09:33.649583+00:00
-- url     : https://prove2.me/submissions/b4aad2e7-0490-4be2-a34c-89015deff424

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
theorem solution (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) {v : (hS D).V} (hv : v ∈ Wb D)
    (h : v ∈ L ⊔ toO (hS D) F0.X) : v ∈ L := by
  have := ((mem_sup_X he hL v).1 h).2
  rwa [((mem_Wb D v).1 hv).mid_eq] at this
