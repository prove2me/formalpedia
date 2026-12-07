-- Prove2me | solution 1 for GlobalTheory.T.field_coefficient_norm_one_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:58:39.046205+00:00
-- url     : https://prove2.me/submissions/84c50726-d093-41a8-adb1-1f3788c4d57f

import Mathlib
import Definitions.hex_f2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwist
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Definitions.hex_5c.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwistStatement
import Theorems.hex_42.hex_72.Thm_GlobalTheory_CompanionTheory_FexTheta_FieldNormOne_fL_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → ¬ L.IsSp → ∀ (g : GL (Fin 2) (Qv v)) (ξ : K) (κ : Kˣ), κ ∈ K1 K → ∀ x : (Qv v)ˣ,
    fL L g (ξ * κ) x * cW L κ = fL L g ξ (x * k1 L κ) := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.FieldNormOne.fL_field | exact GlobalTheory.CompanionTheory.FexTheta.FieldNormOne.fL_field | (intros; apply GlobalTheory.CompanionTheory.FexTheta.FieldNormOne.fL_field <;> assumption)
end _root_.GlobalTheory.T
