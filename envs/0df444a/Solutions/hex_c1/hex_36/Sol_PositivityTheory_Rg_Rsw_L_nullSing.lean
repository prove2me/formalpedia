-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.nullSing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:38:43.008125+00:00
-- url     : https://prove2.me/submissions/ad29cde9-eb85-451b-8c5d-b01d680843a0

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_f0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NullSingOfIdemEx
import Definitions.hex_d8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LNullSing
import Theorems.hex_fb.hex_af.Thm_GlobalTheory_CompanionTheory_NullFr_nullSing_of_idemEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
namespace PositivityTheory.Rg.Rsw.L
theorem _root_.solution : IdemEx → NullSing := GlobalTheory.CompanionTheory.NullFr.nullSing_of_idemEx
end PositivityTheory.Rg.Rsw.L
