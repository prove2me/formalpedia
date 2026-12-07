-- Prove2me | solution 1 for GlobalTheory.NRows.Model.baseChangeConditions_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:39.540777+00:00
-- url     : https://prove2.me/submissions/2380f20d-332f-4cd5-a4e3-1547755a0392

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_ec.hex_f9.Thm_GlobalTheory_NRows_Model_definite_of_tied
import Theorems.hex_a4.hex_68.Thm_GlobalTheory_DesignBC_jointCond_of_definite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.NRows.Model
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (T : Tied hL D) : GlobalDatumCompatibility D :=
  GlobalTheory.DesignBC.jointCond_of_definite D (definite_of_tied T)
end GlobalTheory.NRows.Model
