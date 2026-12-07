-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KOneReps.exists_isReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:22:22.228879+00:00
-- url     : https://prove2.me/submissions/463c15b0-b8ca-484c-a29e-f42b37c64cac

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
import Definitions.hex_77.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
import Definitions.hex_55.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRepresentativesForAdmissibleData
import Theorems.hex_bf.hex_63.Thm_GlobalTheory_CompanionTheory_KOneReps_Idl_add
import Theorems.hex_db.hex_53.Thm_GlobalTheory_CompanionTheory_KOneReps_Idl_neg
import Theorems.hex_a8.hex_54.Thm_GlobalTheory_CompanionTheory_KOneReps_vK_mem
import Theorems.hex_4e.hex_cd.Thm_GlobalTheory_CompanionTheory_KOneReps_reps_of_finite
import Theorems.hex_22.hex_13.Thm_GlobalTheory_CompanionTheory_KOneReps_exists_of_principal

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KOneReps
variable {K : Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
variable {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.KOneReps
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
    ∀ (c : HeckeCharacter K) (M : ∀ v : Pl, LM c v), AdmM M → ∃ R : Finset (Pl →₀ ℤ), IsReps M R := by
  intro K _ _ h2 hc c M hA
  have hM := hA.1
  obtain ⟨R, h1, h3⟩ := reps_of_finite (Tm M) (vKim h2 M hM)
    (by rintro _ ⟨κ, -, rfl⟩; exact vK_mem h2 M hM κ) (fun m => ClassGroup.mk K (Idl M m))
    (by
      intro m hm m' hm' e
      refine exists_of_principal h2 hc M hM _ (sub_mem hm hm') ?_
      have e' : ClassGroup.mk K (Idl M m) = ClassGroup.mk K (Idl M m') := e
      rw [sub_eq_add_neg, Idl_add, Idl_neg, map_mul, map_inv, e', mul_inv_cancel])
  refine ⟨R, h1, fun m hm => ?_⟩
  obtain ⟨r, ⟨hr, a, ⟨κ, hκ, rfl⟩, e⟩, hu⟩ := h3 m hm
  exact ⟨r, ⟨hr, κ, hκ, e⟩, fun r' ⟨hr', κ', hκ', e'⟩ => hu r' ⟨hr', _, ⟨κ', hκ', rfl⟩, e'⟩⟩
end GlobalTheory.CompanionTheory.KOneReps
