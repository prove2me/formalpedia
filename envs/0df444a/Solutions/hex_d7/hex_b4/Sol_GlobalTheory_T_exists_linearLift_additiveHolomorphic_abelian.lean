-- Prove2me | solution 1 for GlobalTheory.T.exists_linearLift_additiveHolomorphic_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:51:39.006576+00:00
-- url     : https://prove2.me/submissions/d94547b9-e937-4988-ad5b-ca9c8e02daa0

import Mathlib
import Definitions.hex_6f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLinearLiftAdditiveHolomorphicAbelian
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_1c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLinearLiftAdditiveHolomorphicAbelianStatement
import Theorems.hex_4a.hex_61.Thm_GlobalTheory_AbelianLetters_exists_linear_lift_of_isGrpPullback
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P P' : Out.PolAV (Sp ℂ)) (φ : P'.A.left ⟶ P.A.left), IsGrpPullback P'.A P.A (spMap (RingHom.id ℂ)) φ → ∀ (u : HolUnif P'.A P'.L P'.g) (g : ℕ) (T : Over (Sp ℂ)) (i : Sp ℂ ⟶ T.left), i ≫ T.hom = 𝟙 _ → ∀ G : (Fin g → ℂ) → (T ⟶ P.A), (∀ z z', G (z + z') = G z * G z') → IsHolTo Set.univ (fun z => i ≫ (G z).left) → ∃ F : (Fin g → ℂ) →ₗ[ℂ] (Fin P'.g → ℂ), (∀ z, (u.ex (F z)).left ≫ φ = i ≫ (G z).left) ∧ (∀ z, G z = 1 → F z ∈ u.Λ) ∧ ∀ (z : Fin g → ℂ) (z' : Fin P'.g → ℂ) (η' : epsR ℂ ⟶ P'.A), IsDerivAt0 (fun z => i ≫ (G z).left) z (η'.left ≫ φ) → u.IsDiff z' η' → z' = F z := by
  first | exact @GlobalTheory.AbelianLetters.exists_linear_lift_of_isGrpPullback | exact GlobalTheory.AbelianLetters.exists_linear_lift_of_isGrpPullback | (intros; apply GlobalTheory.AbelianLetters.exists_linear_lift_of_isGrpPullback <;> assumption)
end _root_.GlobalTheory.T
