-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.top7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:30:06.468283+00:00
-- url     : https://prove2.me/submissions/b95e94df-a53d-414c-9585-8819e83f2ef2

import Definitions.hex_5b.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Top6
import Definitions.hex_d7.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FTfact
import Definitions.hex_1f.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SchDeriv
import Definitions.hex_c2.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerOne
import Definitions.hex_1e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Top7
import Theorems.hex_c8.hex_0a.Thm_PositivityTheory_Rg_Sw_Glob_derivOne
import Theorems.hex_2d.hex_32.Thm_PositivityTheory_Rg_Sw_Glob_fTfact
import Theorems.hex_8b.hex_43.Thm_PositivityTheory_Rg_Sw_Glob_schDeriv
import Theorems.hex_21.hex_56.Thm_PositivityTheory_Rg_Sw_Glob_top6
import Theorems.hex_5d.hex_30.Thm_PositivityTheory_Rg_Sw_Glob_wtc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (hG : GenA) (hId : GIdil) (hC : PositivityTheory.PfSWUS.CoefND) :
    ∀ D n V ψ χ θ μ ω H l s ν Φ, PositivityTheory.PfSWUS.Std D n V ψ χ θ μ ω H l s ν Φ → PositivityTheory.PfSWUS.InRange V n → 1 ≤ n →
      ∀ g, GlobalTheory.Cont.HolValueAt (PositivityTheory.PfSWUS.eis ω H Φ g) (GlobalTheory.StdUnn.s0 V n) (GlobalTheory.StdUnn.thetaInt ω ν Φ g) :=
  top6 fTfact hG schDeriv (derivOne wtc) hId hC
end PositivityTheory.Rg.Sw.Glob
