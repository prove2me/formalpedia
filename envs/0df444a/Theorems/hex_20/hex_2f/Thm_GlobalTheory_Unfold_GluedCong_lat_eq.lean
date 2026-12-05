-- Prove2me | Theorems.hex_20.hex_2f.Thm_GlobalTheory_Unfold_GluedCong_lat_eq
-- name    : GlobalTheory.Unfold.GluedCong.lat_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:48:18.524239+00:00
-- url     : https://prove2.me/theorems/202fb4c6-0c4c-5ef2-bc70-4f160debf56a
-- title:
--   Glued Cong: lat eq
-- statement:
--   The Glued Cong construction uses the lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedFrameCongruentUnitriangularAtPrimes.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GluedFrameCongruentUnitriangularAtPrimes.lean#L25-L35

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalUnitriangularOfLocalCongruence
import Definitions.hex_28.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitAndSmulCompletedLatticeLeAtLevelPrimeStatement
import Definitions.hex_b5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFlagFrameVectorMemRowLatticeStatement
import Definitions.hex_d2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalAdaptedIsometryFrameUpperTriangularExpansioStatement
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameScaleIsUnitAtPrimeOverLevelStatement
import Definitions.hex_ae.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermFamiliesCongrModUnitriangularStatement
import Definitions.hex_0f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedFrameCongruentUnitriangularAtPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GluedCong

theorem GlobalTheory.Unfold.GluedCong.lat_eq (D : D7) (Z : LocDat D) (p : PlF D) (L : LV D) :
    (GlobalTheory.HL.placesOf Z).lat p (L.map (((VS D).frame.equivFun : (VS D).V →ₗ[D.host.E] (Fin (nV D) → D.host.E)).restrictScalars (𝓞 D.host.E))) = lattice₂ D Z.M p L := by sorry
