-- Prove2me | solution 1 for GlobalTheory.T.isIntegrallyClosed_of_isEtaleTowerOverNormalLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:12:10.353502+00:00
-- url     : https://prove2.me/submissions/16fe52b4-767c-4636-b20d-34ca80c31fd1

import Mathlib
import Definitions.hex_e8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedOfIsEtaleTowerOverNormalLocal
import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_b9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedOfIsEtaleTowerOverNormalLocalStatement
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_FieldPair_isIntegrallyClosed_of_isEtTower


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
theorem _root_.solution : ∀ {K L : Type} [Field K] [Field L] (cK : ℂ →+* K) (cL : ℂ →+* L) (r : ℕ) (R : Subring K) (T : Subring L)
    (ι : R →+* T) (ψ : T →+* R) (τ : Fin r → T), IsEtTower cK R cL T ι ψ τ → IsIntegrallyClosed T := by
  first | exact @GlobalTheory.FieldPair.isIntegrallyClosed_of_isEtTower | exact GlobalTheory.FieldPair.isIntegrallyClosed_of_isEtTower | (intros; apply GlobalTheory.FieldPair.isIntegrallyClosed_of_isEtTower <;> assumption)
end _root_.GlobalTheory.T
