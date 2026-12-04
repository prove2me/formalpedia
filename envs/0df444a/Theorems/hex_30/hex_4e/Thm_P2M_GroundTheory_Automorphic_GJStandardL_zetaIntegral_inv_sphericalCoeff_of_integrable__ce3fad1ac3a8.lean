-- Prove2me | Theorems.hex_30.hex_4e.Thm_P2M_GroundTheory_Automorphic_GJStandardL_zetaIntegral_inv_sphericalCoeff_of_integrable__ce3fad1ac3a8
-- name    : P2M_GroundTheory_Automorphic_GJStandardL_zetaIntegral_inv_sphericalCoeff_of_integrable__ce3fad1ac3a8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:22:01.30962+00:00
-- url     : https://prove2.me/theorems/304e9d2e-2ee3-5e6e-8a02-55f87879a4ae
-- title:
--   P2 M Ground Theory Automorphic GJStandard L zeta Integral inv spherical Coeff of integrable  ce3fad1ac3a8: P2 M Ground Theory Automorphic GJStandard L zeta Integral inv spherical Coeff of integrable
-- statement:
--   The P2 M Ground Theory Automorphic GJStandard L zeta Integral inv spherical Coeff of integrable  ce3fad1ac3a8 construction uses the P2 M Ground Theory Automorphic GJStandard L zeta Integral inv spherical Coeff of integrable  ce3fad1ac3a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLDual.lean#L49-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLDual.lean#L49-L75

import Mathlib
import Definitions.hex_02.hex_87.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLUnramified
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal Parabolic
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]

theorem P2M_GroundTheory_Automorphic_GJStandardL_zetaIntegral_inv_sphericalCoeff_of_integrable__ce3fad1ac3a8 [NeZero n]
    (π : Representation ℂ (GL (Fin n) F) V) [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {v₀ : V} {ℓ₀ : Module.Dual ℂ V}
    (hℓ₀K : ℓ₀ ∈ fixedVectors (Representation.dual π) (integralGL F n)) (hℓ₀ : ℓ₀ v₀ = 1) {s : ℂ}
    (hI : Integrable (fun g : GL (Fin n) F ↦ integralIndicator F n (g : Matrix (Fin n) (Fin n) F) *
      Parabolic.matrixCoeff π v₀ ℓ₀ g⁻¹ * detPow g (s + ((n : ℂ) - 1) / 2)) μ) :
    ∃ z' : Fin n → ℂˣ, Spherical.IsSatakeParameter (contragredient π) μ z' ∧
      (∀ i, ‖(z' i : ℂ) * qs F s‖ < 1) ∧
      (∀ t : ℂ, LFunction (contragredient π) t = ∏ i, (1 - (z' i : ℂ) * qs F t)⁻¹) ∧
      zetaIntegral μ (integralIndicator F n) (fun g ↦ Parabolic.matrixCoeff π v₀ ℓ₀ g⁻¹) s =
        (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) * LFunction (contragredient π) s := by sorry

alias «GroundTheory».«Automorphic».«GJStandardL».«zetaIntegral_inv_sphericalCoeff_of_integrable'» := P2M_GroundTheory_Automorphic_GJStandardL_zetaIntegral_inv_sphericalCoeff_of_integrable__ce3fad1ac3a8
