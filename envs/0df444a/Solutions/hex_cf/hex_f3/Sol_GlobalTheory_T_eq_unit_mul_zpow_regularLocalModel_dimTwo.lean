-- Prove2me | solution 1 for GlobalTheory.T.eq_unit_mul_zpow_regularLocalModel_dimTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:36:52.721483+00:00
-- url     : https://prove2.me/submissions/8723deda-605d-43f9-ab21-60d59c108019

import Mathlib
import Definitions.hex_29.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqUnitMulZpowRegularLocalModelDimTwo
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_aa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqUnitMulZpowRegularLocalModelDimTwoStatement
import Theorems.hex_95.hex_be.Thm_GlobalTheory_FieldPair_AdjUnit_eq_unit_mul_zpow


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
theorem _root_.solution : ∀ {L : Type} [Field L] (cL : ℂ →+* L) (Q : Subring L) (hQ : IsLocModel cL Q) (t u : Q),
  Ideal.span {t, u} = (letI := hQ.isLocalRing; IsLocalRing.maximalIdeal Q) → ringKrullDim Q = 2 →
  ∀ E : Place cL, E.IsPrimeOf Q → E.ord (u : L) = 1 →
  ∀ G : L, G ≠ 0 → (∀ P : Place cL, P.IsPrimeOf Q → P.ring ≠ E.ring → P.ord G = 0) →
  ∃ q : Q, IsUnit q ∧ G = (q : L) * (u : L) ^ E.ord G := by
  first | exact @GlobalTheory.FieldPair.AdjUnit.eq_unit_mul_zpow | exact GlobalTheory.FieldPair.AdjUnit.eq_unit_mul_zpow | (intros; apply GlobalTheory.FieldPair.AdjUnit.eq_unit_mul_zpow <;> assumption)
end _root_.GlobalTheory.T
