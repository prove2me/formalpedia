-- Prove2me | Theorems.hex_3a.hex_91.Thm_PositivityTheory_RgGu_NR_cuspPairIrr
-- name    : PositivityTheory.RgGu.NR.cuspPairIrr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:56:55.199766+00:00
-- url     : https://prove2.me/theorems/3a91e4ad-517d-5a84-9655-eaab22d55b0d
-- title:
--   NR: cusp Pair Irr
-- statement:
--   The NR construction uses the cusp Pair Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/CuspPairIrr.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/CuspPairIrr.lean#L16-L16

import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer
import Definitions.hex_9b.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_DerFin
import Definitions.hex_a6.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_JacquetModuleThetaTwist
import Definitions.hex_0f.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_NontrivialOfIsIrreducible
import Definitions.hex_d8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPair
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_f3.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPairIrr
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

theorem PositivityTheory.RgGu.NR.cuspPairIrr : GlobalTheory.BZSeg.CuspPairIrr k := by sorry
