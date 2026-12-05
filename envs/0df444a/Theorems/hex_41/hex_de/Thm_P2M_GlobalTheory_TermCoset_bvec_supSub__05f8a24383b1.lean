-- Prove2me | Theorems.hex_41.hex_de.Thm_P2M_GlobalTheory_TermCoset_bvec_supSub__05f8a24383b1
-- name    : P2M_GlobalTheory_TermCoset_bvec_supSub__05f8a24383b1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:00.733983+00:00
-- url     : https://prove2.me/theorems/41de4002-026b-54af-b6ee-0254c53d1f47
-- title:
--   P2 M Global Theory Term Coset bvec sup Sub  05f8a24383b1: P2 M Global Theory Term Coset bvec sup Sub  05f8a24383b1
-- statement:
--   The P2 M Global Theory Term Coset bvec sup Sub  05f8a24383b1 construction uses the P2 M Global Theory Term Coset bvec sup Sub  05f8a24383b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointTermAndLiftSameRealDoubleCoset.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointTermAndLiftSameRealDoubleCoset.lean#L37-L45

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_84.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointTermAndLiftSameRealDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermCoset
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem P2M_GlobalTheory_TermCoset_bvec_supSub__05f8a24383b1 (a : ℕ) (b : Fin D.R.rS) (hb : b.val < a) :
    Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS b) ∈ supSub D.R.k D.R.rS a := by sorry

alias «GlobalTheory».«TermCoset».«bvec_supSub'» := P2M_GlobalTheory_TermCoset_bvec_supSub__05f8a24383b1
