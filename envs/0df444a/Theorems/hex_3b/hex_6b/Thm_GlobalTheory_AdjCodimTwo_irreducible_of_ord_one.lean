-- Prove2me | Theorems.hex_3b.hex_6b.Thm_GlobalTheory_AdjCodimTwo_irreducible_of_ord_one
-- name    : GlobalTheory.AdjCodimTwo.irreducible_of_ord_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:38:30.346481+00:00
-- url     : https://prove2.me/theorems/3b6b6ab3-c640-5c91-81a1-1ed03067538c
-- title:
--   Adj Codim Two: irreducible of ord one
-- statement:
--   The Adj Codim Two construction uses the irreducible of ord one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleOfOrdOne.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleOfOrdOne.lean#L24-L40

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_b7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApiStatement
import Definitions.hex_e0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueTopFormAlongPrimeDivisorAdjunctionStatement
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoDimLocalModelPrimePlacesAlongParametersStatement
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeModuleGeneratorKaehlerWedgeRegularPairConsStatement
import Definitions.hex_6a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdFreeTopFormEqZeroOfIsPrimeOfStatement
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisOfKaehlerWedgeFreeGeneratorStatement
import Definitions.hex_65.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResiduePlaceOfTwoDimLocalModelStatement
import Definitions.hex_3a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisResidueFieldUniformiserConsStatement
import Definitions.hex_4a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdKaehlerWedgeUniformiserResidueIndependentStatement
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePlaceEvalNeZeroInvMemOfIsUnitStatement
import Definitions.hex_aa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqUnitMulZpowRegularLocalModelDimTwoStatement
import Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdQMapDomainResiduePlaceTransportStatement
import Definitions.hex_82.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleOfOrdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdjCodimTwo

theorem GlobalTheory.AdjCodimTwo.irreducible_of_ord_one {k K : Type} [Field k] [Field K] {c : k →+* K} (P : Place c)
    (x : P.ring) (hx : P.ord (x : K) = 1) : Irreducible x := by sorry
