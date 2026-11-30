-- Prove2me | solution 1 for LateralTheory.E.ChernClassExistence.etale_kummer_chern_cocycle_exists_of_evaluation_values_and_closedness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:04.21719+00:00
-- url     : https://prove2.me/submissions/33221784-e2ec-4386-bc12-a3b6af0ef0fd

import Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
import Definitions.hex_90.hex_21.Def_Development_EtaleCohomology_TateTwists_EtaleFirstChernCochainCoboundaryVanishesSimplexD
import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Theorems.hex_d3.hex_0a.Thm_LateralTheory_E_ChernClassExistence_cx_ext_pf
import Theorems.hex_e8.hex_0b.Thm_LateralTheory_E_ChernClassExistence_res_neg_pf
import Theorems.hex_c8.hex_69.Thm_LateralTheory_EtaleFoundations_etale_first_chern_cochain_closed_of_components
import Theorems.hex_ef.hex_01.Thm_LateralTheory_EtaleFoundations_exists_closed_etale_kummer_chern_class_cochain_of_values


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
theorem _root_.solution (hmk : LeafEvMk) (hd : LeafEvDelta) (h1 : EtaleKummerChernEdgeValuesExistNatural) (h2 : EtaleKummerChernTriangleValuesExistNatural)
    (c1 : EtaleKummerChernCochainCoboundaryVanishesOnEdges) (c2 : EtaleKummerChernCochainCoboundaryVanishesOnTriangles) (c3 : EtaleKummerChernCochainCoboundaryVanishesOnTetrahedra) : LateralTheory.E.ChernCocycleExistenceAndUniqueness.EtaleKummerChernCocycleExists := by
  intro q _ E L hi
  exact LateralTheory.EtaleFoundations.exists_closed_etale_kummer_chern_class_cochain_of_values hmk h1 h2 (LateralTheory.EtaleFoundations.etale_first_chern_cochain_closed_of_components hd cx_ext_pf res_neg_pf c1 c2 c3) q L hi
end LateralTheory.E.ChernClassExistence
