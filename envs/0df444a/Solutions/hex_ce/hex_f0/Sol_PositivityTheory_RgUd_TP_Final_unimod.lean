-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Final.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:07.09692+00:00
-- url     : https://prove2.me/submissions/671e7076-5174-454b-8e10-19b4cd2ba49b

import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceForm
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_NilCore
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_Imports
import Definitions.hex_73.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceFormAlt
import Theorems.hex_43.hex_16.Thm_PositivityTheory_RgUd_TP_Loc_Final_unimod
import Theorems.hex_48.hex_29.Thm_PositivityTheory_RgUd_TP_Loc_Uni_unimod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Final
theorem _root_.solution : TraceForm k → PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k) := Loc.Final.unimod k
end PositivityTheory.RgUd.TP.Final
