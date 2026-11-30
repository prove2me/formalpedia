-- Prove2me | solution 1 for LateralTheory.E.ChernClassExistence.res_neg_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:42.656734+00:00
-- url     : https://prove2.me/submissions/97091280-4088-486a-81fb-8f1dff74f24e

import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_90.hex_21.Def_Development_EtaleCohomology_TateTwists_EtaleFirstChernCochainCoboundaryVanishesSimplexD
import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Theorems.hex_f3.hex_cb.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_res_zero_neg
import Theorems.hex_8f.hex_75.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_sec_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassExistence
namespace LateralTheory.E.ChernClassExistence
theorem _root_.solution : LateralTheory.EtaleFoundations.res_neg := by
  intro q s hs U a
  exact LateralTheory.EtaleFoundations.FirstChernUniqueness.sec_sub (LateralTheory.EtaleFoundations.FirstChernUniqueness.res_zero_neg q s hs) U a 0
end LateralTheory.E.ChernClassExistence
