-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.gaussian_law_of_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:50:06.696031+00:00
-- url     : https://prove2.me/submissions/e7b38cb8-99d3-4cbd-a8b7-41b7b6872f9a

import Definitions.hex_f7.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussTop
import Definitions.hex_da.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_VacKOf
import Definitions.hex_70.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LawNbar
import Definitions.hex_1e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussFinal
import Theorems.hex_7a.hex_6a.Thm_P2M_PositivityTheory_Rg_Sw_Glob_gaussLaw_of__4e235263e848
import Theorems.hex_c2.hex_be.Thm_PositivityTheory_Rg_Sw_Glob_awayIn
import Theorems.hex_46.hex_15.Thm_PositivityTheory_Rg_Sw_Glob_gZSch
import Theorems.hex_53.hex_5c.Thm_PositivityTheory_Rg_Sw_Glob_lNe
import Theorems.hex_7a.hex_e4.Thm_PositivityTheory_Rg_Sw_Glob_lawN_of
import Theorems.hex_4c.hex_6b.Thm_PositivityTheory_Rg_Sw_Glob_lawNbar_of
import Theorems.hex_99.hex_3b.Thm_PositivityTheory_Rg_Sw_Glob_locMul_of
import Theorems.hex_2a.hex_b0.Thm_PositivityTheory_Rg_Sw_Glob_tensInj_of
import Theorems.hex_f3.hex_a5.Thm_PositivityTheory_Rg_Sw_Glob_unipTau
import Theorems.hex_73.hex_13.Thm_PositivityTheory_Rg_Sw_Glob_vacK_of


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
theorem _root_.solution (hW : WEx) (hF : FTfact) : GaussLaw :=
  gaussLaw_of' (vacK_of gZSch (lawN_of unipTau (tensInj_of awayIn))
    (lawNbar_of unipTau hW hF (tensInj_of awayIn) lNe) (locMul_of (tensInj_of awayIn)) lNe) gZSch
end PositivityTheory.Rg.Sw.Glob
