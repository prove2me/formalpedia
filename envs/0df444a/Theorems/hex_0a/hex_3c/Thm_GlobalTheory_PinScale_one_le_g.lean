-- Prove2me | Theorems.hex_0a.hex_3c.Thm_GlobalTheory_PinScale_one_le_g
-- name    : GlobalTheory.PinScale.one_le_g
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:50:18.764431+00:00
-- url     : https://prove2.me/theorems/0a3cbd42-5bef-4350-b7fc-2c54dcaa544f
-- title:
--   Pin Scale: one le g
-- statement:
--   The Pin Scale construction uses the one le g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScaleNormalisedLocalReading.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScaleNormalisedLocalReading.lean#L80-L82

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScaleNormalisedLocalReading
import Theorems.hex_90.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_one_le_g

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
noncomputable section
open GlobalTheory GlobalTheory.PinScale
open Formalism.L2.SG.RealObj

theorem GlobalTheory.PinScale.one_le_g {D : D7} (X : HidaSetting D) : 1 ≤ X.B.g := by sorry
