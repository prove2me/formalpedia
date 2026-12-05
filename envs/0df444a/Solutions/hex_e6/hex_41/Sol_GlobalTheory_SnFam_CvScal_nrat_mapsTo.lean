-- Prove2me | solution 1 for GlobalTheory.SnFam.CvScal.nrat_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:48:58.389603+00:00
-- url     : https://prove2.me/submissions/cfe1cec2-715b-4577-9c9c-1f146f5f2240

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCoset
import Theorems.hex_91.hex_40.Thm_GlobalTheory_SnFam_CvScal_Xa_of_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SnFam GlobalTheory.SnFam.CvScal
variable {D : D7}
theorem solution {T : D.host.E} {F : LFlag (VS D) D.R.rS T} {n} (hn : n ∈ NRat F) :
    ∀ x ∈ Xsp F, n x ∈ Xsp F := by
  intro x hx
  have h1 := hn.2.1 D.R.rS x (by rw [Xa_of_ge F (Nat.le_succ _)]; exact hx)
  rw [Xa_of_ge F le_rfl] at h1
  simpa using add_mem h1 hx
