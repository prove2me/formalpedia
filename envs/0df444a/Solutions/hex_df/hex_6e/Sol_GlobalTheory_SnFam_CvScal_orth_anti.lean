-- Prove2me | solution 1 for GlobalTheory.SnFam.CvScal.orth_anti
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:38.148189+00:00
-- url     : https://prove2.me/submissions/bb747345-a823-4437-9f55-15163f1395d8

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCoset
import Theorems.hex_43.hex_be.Thm_P2M_GlobalTheory_SnFam_CvScal_mem_orth_iff__d1245377c4e6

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
theorem solution {U U' : Submodule D.host.E (VS D).V} (h : U ≤ U') : orth (VS D) U' ≤ orth (VS D) U := by
  intro y hy
  rw [mem_orth_iff'] at hy ⊢
  exact fun x hx => hy x (h hx)
