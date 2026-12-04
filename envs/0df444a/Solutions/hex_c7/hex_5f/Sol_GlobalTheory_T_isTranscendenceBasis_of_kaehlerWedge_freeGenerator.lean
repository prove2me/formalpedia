-- Prove2me | solution 1 for GlobalTheory.T.isTranscendenceBasis_of_kaehlerWedge_freeGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:52:38.689759+00:00
-- url     : https://prove2.me/submissions/27501187-bd62-4ccc-ac8f-f5ca0417b1d6

import Mathlib
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisOfKaehlerWedgeFreeGenerator
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisOfKaehlerWedgeFreeGeneratorStatement
import Theorems.hex_8e.hex_2f.Thm_GlobalTheory_FieldPair_trBasis_of_isFreeGen_dForm
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {L : Type} [Field L] (cL : ℂ →+* L) (Q : Subring L) (hQ : IsLocModel cL Q) (D : ℕ) (x : Fin D → Q), 0 < D →
  IsFreeGen Q (dForm (cL.codRestrict Q hQ.const_mem) x) → TrBasis cL (fun i => (x i : L)) := by
  first | exact @GlobalTheory.FieldPair.trBasis_of_isFreeGen_dForm | exact GlobalTheory.FieldPair.trBasis_of_isFreeGen_dForm | (intros; apply GlobalTheory.FieldPair.trBasis_of_isFreeGen_dForm <;> assumption)
end _root_.GlobalTheory.T
