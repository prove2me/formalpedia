-- Prove2me | Theorems.hex_44.hex_d1.Thm_P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_zero__f446f064859a
-- name    : P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_zero__f446f064859a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:40:09.675398+00:00
-- url     : https://prove2.me/theorems/44d17a71-ee97-5440-8fb2-7f4f97363a08
-- title:
--   P2 M Global Theory Last See Saw Datum is Theta Fun O zero  f446f064859a: P2 M Global Theory Last See Saw Datum is Theta Fun O zero  f446f064859a
-- statement:
--   The P2 M Global Theory Last See Saw Datum is Theta Fun O zero  f446f064859a construction uses the P2 M Global Theory Last See Saw Datum is Theta Fun O zero  f446f064859a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumExistsAtLevelPrimePlace.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastSeeSawDatumExistsAtLevelPrimePlace.lean#L45-L49

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_d2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuumStatement
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceAlongLineDatumOverVacuumSplitPlaceStatement
import Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeesawDatumEqLatticePairOverVacuumStatement
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumExistsAtLevelPrimePlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair)
open GlobalTheory GlobalTheory.LastSeeSawDatum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_zero__f446f064859a (S T : HSp D) : IsThetaFunO ψ S T (0 : WO S T → ℂ) := by sorry

alias «GlobalTheory».«LastSeeSawDatum».«isThetaFunO_zero'» := P2M_GlobalTheory_LastSeeSawDatum_isThetaFunO_zero__f446f064859a
