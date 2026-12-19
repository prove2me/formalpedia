-- Prove2me | solution 1 for GlobalTheory.Fc.S0.PublishedTypesAtPlace.geometricLemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:09:51.475997+00:00
-- url     : https://prove2.me/submissions/76e91858-b4a6-4b51-afed-235d620fd212

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_35.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_3e.hex_db.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducibleBis
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_geometricLemma_of_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.S0
namespace GlobalTheory.Fc.S0
namespace PublishedTypesAtPlace
theorem _root_.solution (h : _root_.GlobalTheory.Fc.S0.PublishedTypesAtPlace) : GlobalTheory.Published.GeometricLemma :=
  GlobalTheory.geometricLemma_of_filtration h.bernsteinZelevinskyFiniteness h.geometricLemmaFiltration
end PublishedTypesAtPlace
end GlobalTheory.Fc.S0
