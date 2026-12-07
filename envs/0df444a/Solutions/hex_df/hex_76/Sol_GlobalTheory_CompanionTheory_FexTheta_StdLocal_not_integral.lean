-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.StdLocal.not_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:37.88248+00:00
-- url     : https://prove2.me/submissions/4ed51e46-fc57-4108-a239-527ef5e0a885

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Definitions.hex_64.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardLocalCoefficientValues
import Theorems.hex_23.hex_a0.Thm_GlobalTheory_CompanionTheory_SphTheta_SplitPiK_ord_of_unit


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.StdLocal
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.StdLocal
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : a⁻¹ ∈ 𝒪[F]) (hb : b⁻¹ ∈ 𝒪[F]) {j : ℤ} (hj : j ≠ 0)
    (h1 : a * ((unifUnit F ^ j : Fˣ) : F) ∈ 𝒪[F])
    (h2 : b * (((unifUnit F ^ j)⁻¹ : Fˣ) : F) ∈ 𝒪[F]) : False := by
  have t0 : ((unifUnit F ^ j : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have p1 : ((unifUnit F ^ j : Fˣ) : F) ∈ 𝒪[F] := by
    have := mul_mem ha h1
    rwa [← mul_assoc, inv_mul_cancel₀ ha0, one_mul] at this
  have p2 : ((unifUnit F ^ j : Fˣ) : F)⁻¹ ∈ 𝒪[F] := by
    have := mul_mem hb h2
    rwa [← mul_assoc, inv_mul_cancel₀ hb0, one_mul, Units.val_inv_eq_inv_val] at this
  have := GlobalTheory.CompanionTheory.SphTheta.SplitPiK.ord_of_unit t0 p1 p2
  rw [ord_unifUnit_zpow] at this
  exact hj this
end GlobalTheory.CompanionTheory.FexTheta.StdLocal
