-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.glue_Lsub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:32.331979+00:00
-- url     : https://prove2.me/submissions/7a64b1cd-ce5d-49e1-9284-43742a4eadc4

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_mem_glue
import Theorems.hex_77.hex_30.Thm_GlobalTheory_LoopC_RowGlue_glue_eq
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_LoopC_RowGlue_hypFrame
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_a1.hex_64.Thm_GlobalTheory_LoopC_RowGlue_mem_orth_X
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
theorem solution (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) :
    Lsub (XS D F0 ⊔ L ⊔ YS D) (lf D F0) = L ⊔ toO (hS D) F0.X := by
  apply le_antisymm
  · refine inf_le_left.trans (sup_le (fun v hv => ?_) le_sup_right)
    have h1 := hv.1
    rw [glue_eq he] at h1
    exact (mem_sup_X he hL v).2 ⟨(mem_orth_X he v).1 hv.2,
      (((hypFrame D).mem_glue (fun w hw => (mem_Wb D w).1 (hL w hw)) v).1 h1).2.2⟩
  · refine le_inf (sup_le_sup_right (fun v hv => ?_) _) fun v hv => (mem_orth_X he v).2 ((mem_sup_X he hL v).1 hv).1
    exact ⟨Submodule.mem_sup_left (Submodule.mem_sup_right hv),
      (mem_orth_X he v).2 fun a => ((mem_Wb D v).1 (hL v hv) a).1⟩
