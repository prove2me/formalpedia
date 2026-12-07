-- Prove2me | Theorems.hex_33.hex_b6.Thm_GlobalTheory_AmpTerm_gval_of_movesTo
-- name    : GlobalTheory.AmpTerm.gval_of_movesTo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:10:11.329998+00:00
-- url     : https://prove2.me/theorems/33b60ff3-a8f6-5fb8-aa10-d2a2e3cd7a3e
-- title:
--   Amp Term: gval of moves To
-- statement:
--   The Amp Term construction uses the gval of moves To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowTermAmplitudeEqMassMulPhase.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowTermAmplitudeEqMassMulPhase.lean#L23-L47

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralsTermsOneDoubleCosetStatement
import Definitions.hex_3a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphismCovolumeEqLatticeMassStatement
import Definitions.hex_6e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelCharacterUnipotentPartOfAdmissibilityWitnesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowEqIffMovedLatticeInnerDataEqStatement
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCosetStatement
import Definitions.hex_7f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowTermAmplitudeEqMassMulPhase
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
open GlobalTheory GlobalTheory.AmpTerm

theorem GlobalTheory.AmpTerm.gval_of_movesTo {D : D7} {T T' : D.host.E} {F00 F : LFlag (VS D) D.R.rS T}
    {F'0 F' : LFlag (VS D) D.R.rS T'} {ρ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    {U U' : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E}
    (h : MovesTo F00 F'0 F F' ρ U U') : Gval F F' = Gval F00 F'0 := by sorry
