-- Prove2me | solution 2 for GlobalTheory.HL.MovedTermLoc.uni_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:21:59.068039+00:00
-- url     : https://prove2.me/submissions/be0f467d-043e-41d9-94e3-983722d78e41

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_b2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTermStatement
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_0c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameWitnessIntegralChangeStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_7f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermUnitaryMoveLocalTermStatement
import Definitions.hex_7b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryExtensionRationalIsometryStatement
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairGramInvariantUnchangedIsometryStatement
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibilityWitnessesCongrModThetaLocalStatement
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledUnitriangularChangeEqLocalImageStatement
import Definitions.hex_d5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsLocalTermAtPlace
import Theorems.hex_9e.hex_d7.Thm_GlobalTheory_Unfold_GenLoc_uni_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.MovedTermLoc
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (hA : Uni A) (hB : Uni B) :
    Uni (A * B) := by
  first
  | exact (GlobalTheory.Unfold.GenLoc.uni_mul hA hB)
  | (intros; exact (GlobalTheory.Unfold.GenLoc.uni_mul hA hB))
  | (apply GlobalTheory.Unfold.GenLoc.uni_mul <;> first | assumption | infer_instance)
