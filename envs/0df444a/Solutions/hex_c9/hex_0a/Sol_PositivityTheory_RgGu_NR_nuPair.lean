-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.nuPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:53:04.915776+00:00
-- url     : https://prove2.me/submissions/ceb1e088-cf94-4d68-ab29-1548698106fc

import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer
import Definitions.hex_9b.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_DerFin
import Definitions.hex_a6.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_JacquetModuleThetaTwist
import Definitions.hex_0f.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_NontrivialOfIsIrreducible
import Definitions.hex_d8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPair
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_f3.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPairIrr
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_f4.hex_f2.Thm_GlobalTheory_T_derivative_jacquet_holds
import Theorems.hex_a8.hex_79.Thm_PositivityTheory_RgGu_NR_derEquiv
import Theorems.hex_31.hex_8a.Thm_PositivityTheory_RgGu_NR_derFin_of
import Theorems.hex_b1.hex_c5.Thm_PositivityTheory_RgGu_NR_jmTheta
import Theorems.hex_99.hex_4f.Thm_PositivityTheory_RgGu_NR_nuPair_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgGu.NR
theorem _root_.solution : GlobalTheory.BZSeg.NuPair k :=
  nuPair_of k (GlobalTheory.T.derivative_jacquet_holds k GlobalTheory.CompanionTheory.BZCuspPair.irrAdm) (jmTheta k) (derFin_of k (derEquiv k))
end PositivityTheory.RgGu.NR
