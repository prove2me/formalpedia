-- Prove2me | solution 1 for GlobalTheory.T.exists_exp_chart_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:06.761698+00:00
-- url     : https://prove2.me/submissions/911651ce-bfa3-46fe-b30c-8f1a31d6b529

import Mathlib
import Definitions.hex_9b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartCoordinates
import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_55.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartCoordinatesStatement
import Theorems.hex_e7.hex_b0.Thm_GlobalTheory_AbelianExp_exists_holUnif
import Theorems.hex_cd.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_AVExp_exists_holUnif
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (g : ℕ), IsAbelianScheme A → Out.RelAmple A L → SmoothOfRelativeDimension g A.hom → ∃ u : HolUnif A (⟨PUnit, fun _ => ⊤, fun _ _ => 1⟩ : LB A.left) g, ∃ (U : A.left.Opens) (t : Fin g → Γ(A.left, U)), IsAffineOpen U ∧ ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U ∧ (∀ D : Γ(A.left, U) →+ ℂ, (∀ a, D (constFn A.hom U a) = 0) → (∀ f f', D (f * f') = valAt' (u.ex 0).left U f * D f' + valAt' (u.ex 0).left U f' * D f) → (∀ i, D (t i) = 0) → D = 0) ∧ HasFDerivAt (fun w i => valAt' (u.ex w).left U (t i)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.AVExp.exists_holUnif | exact GlobalTheory.CompanionTheory.Ar.AVExp.exists_holUnif | (intros; apply GlobalTheory.CompanionTheory.Ar.AVExp.exists_holUnif <;> assumption)
end _root_.GlobalTheory.T
