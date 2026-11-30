-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Restr.Final.restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:37:34.39617+00:00
-- url     : https://prove2.me/submissions/19995fb4-ae7f-4c91-8422-c7cc036fbb7d

import Definitions.hex_02.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PfinDim
import Definitions.hex_56.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PhiEx
import Definitions.hex_2a.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_IsClosedCharpolyEq
import Definitions.hex_95.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_RestrL
import Theorems.hex_ed.hex_49.Thm_PositivityTheory_RgUd_TP_Desc_Restr_Final_restrL
import Theorems.hex_cf.hex_03.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PfinDim_finDim
import Theorems.hex_9e.hex_e9.Thm_PositivityTheory_RgUd_TP_Desc_Restr_Pphi1_phiEx
import Theorems.hex_4f.hex_78.Thm_PositivityTheory_RgUd_TP_Desc_Restr_Ppull2_pullPieces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Desc.Restr.Final
theorem _root_.solution : Restr k := restrL k (Pphi1.phiEx k (PfinDim.finDim k)) Ppull2.pullPieces
end PositivityTheory.RgUd.TP.Desc.Restr.Final
