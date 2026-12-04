-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.glue_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:04.362598+00:00
-- url     : https://prove2.me/submissions/4f5d6178-ac87-42a1-85a2-3e032068a0ff

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {G R S T U : Type} [Group G] [CommRing R] [CommRing S] [CommRing T] [CommRing U] {m : ℕ}
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution (f₁ : R →+* S) (f₂ : R →+* T) (q₁ : S →+* U) (q₂ : T →+* U)
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (hq : ∀ s t, q₁ s = q₂ t → ∃ x, f₁ x = s ∧ f₂ x = t) (n₁ : GL (Fin m) S) (n₂ : GL (Fin m) T)
    (h : Matrix.GeneralLinearGroup.map q₁ n₁ = Matrix.GeneralLinearGroup.map q₂ n₂) :
    ∃ n : GL (Fin m) R, Matrix.GeneralLinearGroup.map f₁ n = n₁ ∧ Matrix.GeneralLinearGroup.map f₂ n = n₂ := by
  have h' : Matrix.GeneralLinearGroup.map q₁ n₁⁻¹ = Matrix.GeneralLinearGroup.map q₂ n₂⁻¹ := by
    rw [map_inv, map_inv, h]
  choose X hX1 hX2 using fun a b => hq ((n₁ : Matrix (Fin m) (Fin m) S) a b) ((n₂ : Matrix (Fin m) (Fin m) T) a b)
    (congrArg (fun x : GL (Fin m) U => (x : Matrix (Fin m) (Fin m) U) a b) h)
  choose Y hY1 hY2 using fun a b => hq (((n₁⁻¹ : GL (Fin m) S) : Matrix (Fin m) (Fin m) S) a b)
    (((n₂⁻¹ : GL (Fin m) T) : Matrix (Fin m) (Fin m) T) a b)
    (congrArg (fun x : GL (Fin m) U => (x : Matrix (Fin m) (Fin m) U) a b) h')
  have x1 : (Matrix.of X).map f₁ = n₁ := Matrix.ext hX1
  have x2 : (Matrix.of X).map f₂ = n₂ := Matrix.ext hX2
  have y1 : (Matrix.of Y).map f₁ = (n₁⁻¹ : GL (Fin m) S) := Matrix.ext hY1
  have y2 : (Matrix.of Y).map f₂ = (n₂⁻¹ : GL (Fin m) T) := Matrix.ext hY2
  have hM : ∀ A B : Matrix (Fin m) (Fin m) R, A.map f₁ = B.map f₁ → A.map f₂ = B.map f₂ → A = B :=
    fun A B h1 h2 => Matrix.ext fun a b => hf _ _ (congrFun (congrFun h1 a) b) (congrFun (congrFun h2 a) b)
  refine ⟨⟨Matrix.of X, Matrix.of Y, hM _ _ ?_ ?_, hM _ _ ?_ ?_⟩, Units.ext x1, Units.ext x2⟩
  · rw [Matrix.map_mul, x1, y1, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, x2, y2, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, x1, y1, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, x2, y2, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
end UpperTheory.V.Loc.OrdinaryDeformation
