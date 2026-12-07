-- Prove2me | solution 1 for PositivityTheory.rg.gu.hered2.whitHeredity_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:24.692403+00:00
-- url     : https://prove2.me/submissions/12948f72-afd0-4c77-8a0b-fa9ce75453b2

import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_fb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredity
import Definitions.hex_96.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerHeredity_Replay
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_CompanionTheory_Rodier_whitHeredity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.rg PositivityTheory.rg.gu PositivityTheory.rg.gu.hered2
namespace PositivityTheory.rg.gu.hered2
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
      WhitHeredity k :=
  fun k _ _ _ _ => GlobalTheory.CompanionTheory.Rodier.whitHeredity k
end PositivityTheory.rg.gu.hered2
