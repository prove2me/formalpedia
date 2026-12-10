-- Prove2me | Theorems.hex_41.hex_3f.Thm_GlobalTheory_SmoothRetract_sum_pderiv_mul_tang
-- name    : GlobalTheory.SmoothRetract.sum_pderiv_mul_tang
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:09:05.256583+00:00
-- url     : https://prove2.me/theorems/413f80d0-07bd-527e-800c-31dc98dc85c4
-- title:
--   Smooth Retract: sum pderiv mul tang
-- statement:
--   The Smooth Retract construction uses the sum pderiv mul tang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStandardSmoothRetractOfSmooth.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStandardSmoothRetractOfSmooth.lean#L39-L44

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_25.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsWitnessesOfFormallySmoothQuotient
import Definitions.hex_e9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPresentationRelationsCombinationNormalStatement
import Definitions.hex_d2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardSmoothRetractOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SmoothRetract
open MvPolynomial
variable {R₀ : Type} [CommRing R₀] {n r : ℕ}

theorem GlobalTheory.SmoothRetract.sum_pderiv_mul_tang (g : Fin r → MvPolynomial (Fin n) R₀)
    (a : Fin n → Fin r → MvPolynomial (Fin n) R₀) (j : Fin r) (l : Fin n) :
    ∑ i, pderiv i (g j) * tang g a i l =
      pderiv l (g j) + ∑ i, pderiv i (g j) * ∑ k, a i k * pderiv l (g k) := by sorry
