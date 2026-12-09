-- Prove2me | Theorems.hex_10.hex_8d.Thm_P2M_GlobalTheory_FinPl_DatumBack_half_le_sum__0f00aea8c0da
-- name    : P2M_GlobalTheory_FinPl_DatumBack_half_le_sum__0f00aea8c0da
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:01:12.025403+00:00
-- url     : https://prove2.me/theorems/108d2851-f012-5038-adfe-18bc5ae1ea40
-- title:
--   P2 M Global Theory Fin Pl Datum Back half le sum  0f00aea8c0da: P2 M Global Theory Fin Pl Datum Back half le sum  0f00aea8c0da
-- statement:
--   The P2 M Global Theory Fin Pl Datum Back half le sum  0f00aea8c0da construction uses the P2 M Global Theory Fin Pl Datum Back half le sum  0f00aea8c0da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L258-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDatumCarriedBackToBaseVacuum.lean#L258-L261

import Mathlib
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_47.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUnique
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDatumCarriedBackToBaseVacuum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.DatumBack
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.FinPl.OverProof GlobalTheory.FinPl.LatMem
variable {D : D7} {S T : HSp D}

theorem P2M_GlobalTheory_FinPl_DatumBack_half_le_sum__0f00aea8c0da {e : AE D} (he : e * cA D e = 0) : half S T (cA D e) ≤ half S T (e + cA D e) := by sorry

alias «GlobalTheory».«FinPl».«DatumBack».«half_le_sum'» := P2M_GlobalTheory_FinPl_DatumBack_half_le_sum__0f00aea8c0da
