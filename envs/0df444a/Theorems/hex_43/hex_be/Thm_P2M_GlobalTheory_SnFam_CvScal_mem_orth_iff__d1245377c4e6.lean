-- Prove2me | Theorems.hex_43.hex_be.Thm_P2M_GlobalTheory_SnFam_CvScal_mem_orth_iff__d1245377c4e6
-- name    : P2M_GlobalTheory_SnFam_CvScal_mem_orth_iff__d1245377c4e6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:25:44.52761+00:00
-- url     : https://prove2.me/theorems/43be5206-df7b-5240-9fe8-2f39ea856f32
-- title:
--   P2 M Global Theory Sn Fam Cv Scal mem orth iff  d1245377c4e6: P2 M Global Theory Sn Fam Cv Scal mem orth iff  d1245377c4e6
-- statement:
--   The P2 M Global Theory Sn Fam Cv Scal mem orth iff  d1245377c4e6 construction uses the P2 M Global Theory Sn Fam Cv Scal mem orth iff  d1245377c4e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairIsScalarInUnipotentRadicalDoubleCoset.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PairIsScalarInUnipotentRadicalDoubleCoset.lean#L12-L14

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCoset
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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

theorem P2M_GlobalTheory_SnFam_CvScal_mem_orth_iff__d1245377c4e6 {U : Submodule D.host.E (VS D).V} {y : (VS D).V} :
    y ∈ orth (VS D) U ↔ ∀ x ∈ U, (VS D).hT x y = 0 := by sorry

alias «GlobalTheory».«SnFam».«CvScal».«mem_orth_iff'» := P2M_GlobalTheory_SnFam_CvScal_mem_orth_iff__d1245377c4e6
