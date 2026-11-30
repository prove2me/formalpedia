-- Prove2me | Theorems.hex_46.hex_d9.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_and_integral_mul_coeff_eq
-- name    : GroundTheory.Automorphic.GodementJacquet.integrable_and_integral_mul_coeff_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:02.217138+00:00
-- url     : https://prove2.me/theorems/46d95008-ec03-51f1-8892-01d604ebafef
-- title:
--   Godement Jacquet: integrable and integral mul coeff eq
-- statement:
--   The Godement Jacquet construction uses the integrable and integral mul coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L170-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalFECoeff.lean#L170-L278

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_74.hex_4a.Def_GroundTheory_AutomorphicForms_MeasuresParabolic
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {α : Type*} [LinearOrder α] {β : Fin n → α} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.GodementJacquet.integrable_and_integral_mul_coeff_eq (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    {K : Subgroup (GL (Fin n) F)} (hKc : IsCompact (K : Set (GL (Fin n) F)))
    (hKo : IsOpen (K : Set (GL (Fin n) F))) (hK0 : ∀ k ∈ K, k ∈ integralGL F n)
    {lam : Module.Dual ℂ (parabolicIndSpace F n β σ)}
    (hlam : ∀ k ∈ K, ∀ ψ, lam (parabolicInd F n β σ k ψ) = lam ψ)
    {φ : parabolicIndSpace F n β σ} (hφ : φ ∈ fixedVectors (parabolicInd F n β σ) K)
    {R : Finset (GL (Fin n) F)} {ℓ : GL (Fin n) F → Module.Dual ℂ W}
    (hdec : ∀ ψ ∈ fixedVectors (parabolicInd F n β σ) K,
      lam ψ = ∑ x ∈ R, ℓ x ((ψ : GL (Fin n) F → W) x))
    {H : GL (Fin n) F → ℂ} (hHl : ∀ k ∈ K, ∀ g, H (k * g) = H g)
    (hHr : ∀ k ∈ K, ∀ g, H (g * k) = H g)
    (hHc : ∀ j : ℤ, HasCompactSupport ({g : GL (Fin n) F | ordDet g = j}.indicator H))
    (hint : ∀ x ∈ R, Integrable (fun g => H g * ℓ x ((φ : GL (Fin n) F → W) (x * g))) μ) :
    Integrable (fun g => H g * lam (parabolicInd F n β σ g φ)) μ ∧
      ∫ g, H g * lam (parabolicInd F n β σ g φ) ∂μ =
        ∑ x ∈ R, ∫ g, H g * ℓ x ((φ : GL (Fin n) F → W) (x * g)) ∂μ := by sorry
