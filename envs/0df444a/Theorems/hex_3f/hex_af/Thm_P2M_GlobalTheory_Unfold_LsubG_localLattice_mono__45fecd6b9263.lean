-- Prove2me | Theorems.hex_3f.hex_af.Thm_P2M_GlobalTheory_Unfold_LsubG_localLattice_mono__45fecd6b9263
-- name    : P2M_GlobalTheory_Unfold_LsubG_localLattice_mono__45fecd6b9263
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:46.041764+00:00
-- url     : https://prove2.me/theorems/3fafb31c-d908-5a06-b3df-f7bcb2ef8300
-- title:
--   P2 M Global Theory Unfold Lsub G local Lattice mono  45fecd6b9263: P2 M Global Theory Unfold Lsub G local Lattice mono  45fecd6b9263
-- statement:
--   The P2 M Global Theory Unfold Lsub G local Lattice mono  45fecd6b9263 construction uses the P2 M Global Theory Unfold Lsub G local Lattice mono  45fecd6b9263 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerPreimageEqOfLocalInnerLatticeEq.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerPreimageEqOfLocalInnerLatticeEq.lean#L52-L53

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerPreimageEqOfLocalInnerLatticeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.LsubG
variable {D : D7}

theorem P2M_GlobalTheory_Unfold_LsubG_localLattice_mono__45fecd6b9263 (Z : LocDat D) (p : PlF D) {Λ Λ' : LV D} (h : Λ ≤ Λ') : lattice₂ D Z.M p Λ ≤ lattice₂ D Z.M p Λ' := by sorry

alias «GlobalTheory».«Unfold».«LsubG».«localLattice_mono'» := P2M_GlobalTheory_Unfold_LsubG_localLattice_mono__45fecd6b9263
