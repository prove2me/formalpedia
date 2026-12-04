-- Prove2me | Theorems.hex_0d.hex_bf.Thm_GlobalTheory_Equiv_StdSpace_vStd_iff_isStdSpace
-- name    : GlobalTheory.Equiv.StdSpace.vStd_iff_isStdSpace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:43:31.588337+00:00
-- url     : https://prove2.me/theorems/0dbfee48-daae-5afe-b98f-59724ea63f5d
-- title:
--   Std Space: v Std iff is Std Space
-- statement:
--   The Std Space construction uses the v Std iff is Std Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IdentityClassLatticeEqSelfDualFrameLattice.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IdentityClassLatticeEqSelfDualFrameLattice.lean#L45-L47

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Equiv GlobalTheory.Equiv.StdSpace
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Equiv.StdSpace.vStd_iff_isStdSpace (D : D7) (i : Fin D.R.m) :
    Formalism.IndefR.FWT.VStd D i ↔ GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.IsStdSpace (Vc D i) := by sorry
