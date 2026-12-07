-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.Orth.ct_unit_of_integral_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:43.666008+00:00
-- url     : https://prove2.me/submissions/0b5f96ed-39a8-4ce9-af65-bf4bea4b11c8

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fa.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSumStatement
import Definitions.hex_e1.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphismStatement
import Definitions.hex_51.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuationStatement
import Definitions.hex_d1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicRealPartPropertiesStatement
import Definitions.hex_93.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedStandardValuesAtIntegralStatement
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Definitions.hex_31.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitTranslateValuation
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_19.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharactersTrivialOfNonzeroAverage
import Theorems.hex_c6.hex_c5.Thm_GlobalTheory_CompanionTheory_FexTheta_Orth_ct_mul
import Theorems.hex_f7.hex_0f.Thm_GlobalTheory_CompanionTheory_FexTheta_measurePreserving_mulLeft_unQ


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Orth
open GlobalTheory.CompanionTheory.FexTheta.ProdSum GlobalTheory.CompanionTheory.ThetaUnits
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.FexTheta.Orth
theorem _root_.solution (L : LM c v) (h : ∫ x in unQ v, L.ct x ∂multHaar (Qv v) ≠ 0) :
    ∀ e ∈ unQ v, L.ct e = 1 := by
  intro e he
  have h1 := (measurePreserving_mulLeft_unQ v e he).integral_comp' (fun x => L.ct x)
  have h2 : ∀ x, L.ct (MeasurableEquiv.mulLeft e x) = L.ct e * L.ct x := fun x => ct_mul L e x
  simp_rw [h2] at h1
  rw [integral_const_mul] at h1
  exact mul_right_cancel₀ h (by rw [h1, one_mul])
end GlobalTheory.CompanionTheory.FexTheta.Orth
